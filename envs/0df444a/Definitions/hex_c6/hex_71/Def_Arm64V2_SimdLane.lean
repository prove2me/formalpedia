-- Prove2me | Definitions.hex_c6.hex_71.Def_Arm64V2_SimdLane
-- name    : Arm64V2_SimdLane
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T22:16:01.737507+00:00
-- url     : https://prove2.me/theorems/c6718ee0-9a37-5292-bbfa-8c932b48628b
-- title:
--   Arm64 semantics v2 — Arm64.V2.simdLane: AdvSIMD load/store single structure
-- statement:
--   Part of semantics v2 of the AArch64 Linux user-process model on prove2.me: the CPU as a parameter (what Linux reports to a process: `AT_HWCAP`, `AT_HWCAP2`, the emulated `MIDR_EL1`), four further instruction groups, and `SIGILL` for an instruction whose capability bit the CPU does not report. New for prove2.me, not part of google-deepmind/code-verification; it extends DeepMind's `Arm64.Trusted` (the `Def_Arm64_*` bundles) without changing it. Source: [Def_Arm64V2_SimdLane.lean](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/Definitions/Def_Arm64V2_SimdLane.lean); design and the checks behind it (differential tests against qemu-user and Unicorn, capability tables against LLVM and QEMU): the repository's [README](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/README.md) and [DESIGN-v2.md](https://github.com/dbenbenn/arm64-semantics-p2m/blob/44dee51eb6a96ef0e9a9c13b90d17265a1f1a976/DESIGN-v2.md).
-- source:
--   dbenbenn/arm64-semantics-p2m, semantics v2 (new for prove2.me; extends google-deepmind/code-verification Arm64.Trusted, Apache License 2.0), https://github.com/dbenbenn/arm64-semantics-p2m/blob/main/Definitions/Def_Arm64V2_SimdLane.lean

/-
New for prove2.me (semantics v2); not part of upstream google-deepmind/code-verification.
Licensed under the Apache License, Version 2.0, like the rest of this repository.
-/

module

public import Definitions.hex_b5.hex_0f.Def_Arm64V2_Ext
public import Definitions.hex_f3.hex_f8.Def_Arm64V2_BaseReqs

/-!
# `Arm64.V2.simdLane`: AdvSIMD load/store single structure

The Arm ARM (DDI 0487) encoding classes "Advanced SIMD load/store single structure" and
"Advanced SIMD load/store single structure (post-indexed)":

```
no offset:   0 Q 0011010 L R 00000 opcode S size Rn Rt
post-index:  0 Q 0011011 L R Rm    opcode S size Rn Rt      (Rm = 31: immediate post-index)
```

with the instructions `LD1`–`LD4` / `ST1`–`ST4` (single structure, `{Vt.T, ...}[index]`) and
`LD1R`–`LD4R` (load single structure and replicate). The number of registers is
`selem = UInt(opcode<0>:R) + 1`; the element size and lane index come from `opcode<2:1>`, `S` and
`size` (`laneShape`, the shared ASL decode of the class).

**Overlap with v1.** v1's `Arm64.decode` already handles the `selem = 1` forms with `R = 0`
(`LD1`/`ST1` single structure, `.simdLdSt1Single` / `.st1SinglePost`, and `LD1R`, `.simdLd1r`);
`decodeSimdLane` rejects those. It also rejects every UNDEFINED encoding. One documented overlap
remains: v1 decodes **every** word `0 Q 0011011 0 0 Rm ...` (store, `R = 0`, post-index) as
`.st1SinglePost`, including the `ST3 {...}[i], [Xn], ...` post-index forms (`opcode<0> = 1`), which v1
then ends with `.Exception "unsupported AdvSIMD: st1SinglePost ..."`. `decodeSimdLane` decodes those
`ST3` words too, with their Arm ARM meaning, but v2's decoder never reaches it for them (v1 first).

**Memory conventions** are v1's (`simdLdSt1Single`, `simdLdStMulti`, `simdLd1r` in
`Def_Arm64_ISA_Eval`): base `SP` must be 16-byte aligned (`SP alignment fault`); the whole
transfer `[address, address + selem * ebytes)` is checked once with `canRead` / `canWrite` before any
element is accessed, and a failed check ends the run with `.Exception "permission fault"` and no
other state change; no data-alignment check (Normal memory, `SCTLR_EL1.A = 0`).
-/

@[expose] public section

namespace Arm64.V2

/-- A word of the two "load/store single structure" classes, as its raw fields. -/
structure SimdLaneInstr where
  /-- `L`: load (`true`) or store. -/
  isLoad : Bool
  /-- `Q`: 128-bit (`true`) or 64-bit arrangement. -/
  q : Bool
  /-- `R`: low bit of `selem - 1`. -/
  rBit : Bool
  /-- Post-index class (bit 23). -/
  postIdx : Bool
  /-- `Rm` of the post-index class (`31`: immediate post-index by the transfer size). `0` in the
  no-offset class. -/
  rm : BitVec 5
  opcode : BitVec 3
  sBit : Bool
  size : BitVec 2
  /-- Base register (`31` is `SP`). -/
  rn : Reg
  /-- First transfer register `Vt`; the others are `Vt+1`, ... modulo 32. -/
  vt : BitVec 5
  deriving DecidableEq, Repr

/-- The decoded shape of a single-structure transfer (ASL shared decode). -/
structure LaneShape where
  /-- Number of registers, `1`–`4`. -/
  selem : Nat
  /-- Element width. -/
  msz : MemWidth
  /-- Lane index (`0` when `replicate`). -/
  index : Nat
  /-- Load and replicate (`LD1R`–`LD4R`). -/
  replicate : Bool
  deriving Repr

/-- Shared decode of the Arm ARM "Advanced SIMD load/store single structure" classes
(`LD1`–`LD4`, `ST1`–`ST4` single structure, `LD1R`–`LD4R`); `none` where the ASL says
`UNDEFINED`.

```
selem = UInt(opcode<0>:R) + 1
case opcode<2:1> of
  when 3  if L == '0' || S == '1' then UNDEFINED; scale = UInt(size); replicate = TRUE
  when 0  index = UInt(Q:S:size)
  when 1  if size<0> == '1' then UNDEFINED; index = UInt(Q:S:size<1>)
  when 2  if size<1> == '1' then UNDEFINED
          if size<0> == '0' then index = UInt(Q:S)
          else if S == '1' then UNDEFINED else index = UInt(Q); scale = 3
```
-/
def laneShape (i : SimdLaneInstr) : Option LaneShape :=
  let selem := (if i.opcode.getLsbD 0 then 2 else 0) + (if i.rBit then 1 else 0) + 1
  let qN := if i.q then 1 else 0
  let sN := if i.sBit then 1 else 0
  match (i.opcode.extractLsb' 1 2).toNat with
  | 3 =>
    if !i.isLoad || i.sBit then none
    else some { selem, msz := MemWidth.ofBits i.size, index := 0, replicate := true }
  | 0 => some { selem, msz := .B8, index := qN * 8 + sN * 4 + i.size.toNat, replicate := false }
  | 1 =>
    if i.size.getLsbD 0 then none
    else some { selem, msz := .H16, index := qN * 4 + sN * 2 + (if i.size.getLsbD 1 then 1 else 0),
                replicate := false }
  | _ =>
    if i.size.getLsbD 1 then none
    else if !i.size.getLsbD 0 then
      some { selem, msz := .W32, index := qN * 2 + sN, replicate := false }
    else if i.sBit then none
    else some { selem, msz := .X64, index := qN, replicate := false }

/-- The words of the class that v1's `Arm64.decode` already decodes with their Arm ARM meaning:
`R = 0` with `opcode<0> = 0` (`LD1`/`ST1` single structure and `LD1R`). -/
def SimdLaneInstr.v1Handles (i : SimdLaneInstr) : Bool :=
  !i.rBit && !i.opcode.getLsbD 0

/-- Decoder of the extension. Accepts the two classes, minus UNDEFINED encodings and the forms v1
handles (`SimdLaneInstr.v1Handles`). -/
def decodeSimdLane (w : BitVec 32) : Option SimdLaneInstr :=
  -- no offset: 0 Q 0011010 L R 00000 ...; post-index: 0 Q 0011011 L R Rm ...
  let noOff := (w &&& 0xbf9f0000#32) == 0x0d000000#32
  let post := (w &&& 0xbf800000#32) == 0x0d800000#32
  if !(noOff || post) then none
  else
    let i : SimdLaneInstr :=
      { isLoad := w.getLsbD 22, q := w.getLsbD 30, rBit := w.getLsbD 21, postIdx := w.getLsbD 23,
        rm := w.extractLsb' 16 5, opcode := w.extractLsb' 13 3, sBit := w.getLsbD 12,
        size := w.extractLsb' 10 2, rn := Reg.fromSPBits (w.extractLsb' 5 5),
        vt := w.extractLsb' 0 5 }
    if (laneShape i).isNone || i.v1Handles then none else some i

/-- Execute a single-structure load/store (Arm ARM, "Shared decode for all encodings" and
"Operation" of `LD1`–`LD4`/`ST1`–`ST4` (single structure) and `LD1R`–`LD4R`):

```
address = if n == 31 then (CheckSPAlignment(); SP[]) else X[n]; offs = 0
for s = 0 to selem-1
  if replicate: V[t, datasize] = Replicate(Mem[address+offs, ebytes])      -- upper bits zeroed
  elif load:    rval = V[t]; Elem[rval, index, esize] = Mem[address+offs, ebytes]; V[t] = rval
  else:         Mem[address+offs, ebytes] = Elem[V[t], index, esize]
  offs = offs + ebytes; t = (t + 1) MOD 32
if wback: (if m != 31 then offs = X[m]); X[n]/SP = address + offs
```

The permission check covers the whole transfer before any access, as in v1. -/
def execSimdLane (i : SimdLaneInstr) (s : State) : State :=
  match laneShape i with
  | none =>
    -- Unreachable from `decodeSimdLane` (it rejects UNDEFINED encodings).
    s.setStatus (.Exception "UNDEFINED: AdvSIMD load/store single structure")
  | some sh =>
    if !checkRegSPAligned s i.rn then
      s.setStatus (.Exception "SP alignment fault")
    else
      let ebytes := sh.msz.bytes
      let esize := ebytes * 8
      let ea := s.readReg64 i.rn
      let total := sh.selem * ebytes
      let addrOf (k : Nat) : BitVec 64 := ea + BitVec.ofNat 64 (k * ebytes)
      let regOf (k : Nat) : BitVec 5 := i.vt + BitVec.ofNat 5 k
      let finish (s' : State) : State :=
        if i.postIdx then
          let inc := if i.rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits i.rm)
          (s'.writeReg64 i.rn (ea + inc)).advancePC
        else s'.advancePC
      if i.isLoad then
        if !s.mem.canRead ea total then
          s.setStatus (.Exception "permission fault")
        else
          let s' := (List.range sh.selem).foldl (fun (acc : State) k =>
            let elem := (s.mem.readSized sh.msz false (addrOf k)).zeroExtend 128
            let v :=
              if sh.replicate then mapSimdLanes i.q esize 0#128 (fun _ => elem)
              else setSimdLane (acc.readVReg128 (regOf k)) esize sh.index elem
            acc.writeVReg128 (regOf k) v) s
          finish s'
      else
        if !s.mem.canWrite ea total then
          s.setStatus (.Exception "permission fault")
        else
          let m' := (List.range sh.selem).foldl (fun (m : Memory) k =>
            let lane := (getSimdLane (s.readVReg128 (regOf k)) esize sh.index).truncate 64
            m.writeSized sh.msz (addrOf k) lane) s.mem
          finish (s.setMem m')

/-- The AdvSIMD load/store single structure extension. Every instruction needs `HWCAP_FP` and
`HWCAP_ASIMD` (`CheckFPAdvSIMDEnabled64`); no further feature. -/
def simdLane : Ext where
  Instr := SimdLaneInstr
  decode := decodeSimdLane
  reqs _ := fpsimd
  exec := execSimdLane

end Arm64.V2


