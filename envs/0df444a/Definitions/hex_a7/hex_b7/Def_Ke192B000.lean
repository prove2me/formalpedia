-- Prove2me | Definitions.hex_a7.hex_b7.Def_Ke192B000
-- name    : Ke192B000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-29T20:30:31.803779+00:00
-- url     : https://prove2.me/theorems/a7b7e7c3-13f4-45a4-bf01-4d9ed87ff71b
-- title:
--   Definitions bundle Ke192B000
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, carved for this platform from the Lean development *Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true* by the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs). The declarations and their proofs are that development's. It formalizes the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 219 declarations of that development: 171 definitions, 27 inductive types or structures, 1 instance and 20 theorems. The definitions and types are `AesGcmFw.Done`, `AesGcmFw.P`, `AesGcmFw.Reach`, `AesGcmFw.Readable`, `AesGcmFw.Slice`, `AesGcmFw.hi`, `AesGcmFw.lo`, `AesGcmFw.mkS`, `AesGcmFw.pm`, `AesGcmFw.rev64`, `AesGcmFw.revD`, `AesGcmFw.upd`, `AesGcmGh.G`, `AesGcmGh.K`, `AesGcmGh.Pgcm`, `AesGcmGh.Rc`, `AesGcmGh.c64`, `AesGcmGh.phi`, `AesGcmGh.poly`, `AesGcmGh.polyOf`, `AesGcmGh.vstep`, `AesGcmGh.ι`, `AesGcmKdec.L16`, `AesGcmKdec.accH`, `AesGcmKdec.accL`, `AesGcmKdec.accM`, `AesGcmKdec.addTop`, `AesGcmKdec.aesePerm`, `AesGcmKdec.aggSum`, `AesGcmKdec.bswap32`, `AesGcmKdec.mcByte`, `AesGcmKdec.red8`, `AesGcmKdec.rev32q`, `AesGcmKdec.swap64`, `AesGcmKdec.wst`, `AesGcmKenc192.A`, `AesGcmKenc192.A.den`, `AesGcmKenc192.Acc`, `AesGcmKenc192.Agree`, `AesGcmKenc192.At` and 158 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Fw_Call`, `Fw_Exec`, `Fw_Mem`, `Fw_MkS`, `Fw_Program`, `Fw_Vec`, `Ghash_Field`, `Ghash_Math`, `Kdec_Aes`, `Kdec_Agg`, `Kdec_Ctr`, `Kenc192_BodyChain`, `Kenc192_BodyMath`, `Kenc192_BodyRegs`, `Kenc192_Casc1Chain`, `Kenc192_Casc1Regs`, `Kenc192_Casc2Chain`, `Kenc192_Casc2Regs`, `Kenc192_Casc3Chain`, `Kenc192_Casc3Regs`, `Kenc192_Casc4Chain`, `Kenc192_Casc4Regs`, `Kenc192_Casc5Chain`, `Kenc192_Casc5Regs`, `Kenc192_Casc6Chain`, `Kenc192_Casc6Regs`, `Kenc192_Casc7Chain`, `Kenc192_Casc7Regs`, `Kenc192_FinChain`, `Kenc192_FinS`, `Kenc192_FrontMath`, `Kenc192_GlueBack`, `Kenc192_GlueLayout`, `Kenc192_GluePre`, `Kenc192_Iface`, `Kenc192_LoadChain`, `Kenc192_LoadRegs`, `Kenc192_Loop`, `Kenc192_LoopChain`, `Kenc192_LoopInv`, `Kenc192_LoopMath`, `Kenc192_Ops`, `Kenc192_Pro`, `Kenc192_ProMem`, `Kenc192_Run`, `Kenc192_Stage1Chain`, `Kenc192_Stage1Regs`, `Kenc192_Stage2Chain`, `Kenc192_Stage2Regs`, `Kenc192_Stage3Chain`, `Kenc192_Stage3Regs`, `Kenc192_Stage4Chain`, `Kenc192_Stage4Regs`, `Kenc192_Stage5Chain`, `Kenc192_Stage5Regs`, `Kenc192_Sym`, `Kenc192_Sym2`, `Kenc192_TailChain`, `Kenc192_TailRegs`, `Kenc192_TlInv`, `Kenc192_TlMath`, `Kenc192_Wok`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`.
--
--   **Imported by** (directly, in this split): the bundle `Ke192B002`; the statements `AesGcmKdec.ctr_bytes_e192`, `AesGcmKenc192.RdT.perm_e192`, `AesGcmKenc192.Rd.perm_e192`, `AesGcmKenc192.Sim.cons_e192`, `AesGcmKenc192.Sim.nil_e192`, `AesGcmKenc192.Wr.perm_e192`, `AesGcmKenc192.acc_step_e192`, `AesGcmKenc192.aes12_gctr_e192`, `AesGcmKenc192_after_loop_e192`, `AesGcmKenc192_ctrBlk_bytes_e192`, `AesGcmKenc192.fr_xi_block_e192`, `AesGcmKenc192.from_cc2_e192`, `AesGcmKenc192.from_cc4_e192`, `AesGcmKenc192.from_cc7_e192`, `AesGcmKenc192.front_run_e192`, `AesGcmKenc192.ghash_acc_e192`, `AesGcmKenc192.head_regs_e192`, `AesGcmKenc192.head_x_e192`, `AesGcmKenc192.loop_run_e192`, `AesGcmKenc192.main_nonempty_e192`, `AesGcmKenc192.one_ldp_off_e192`, `AesGcmKenc192.one_ldp_post_e192`, `AesGcmKenc192.one_ldr_off_e192`, `AesGcmKenc192.one_ldrd_off_e192`, `AesGcmKenc192.one_pure_e192`, `AesGcmKenc192.one_stp_post_e192`, `AesGcmKenc192.reachHead_e192`, `AesGcmKenc192.rel_self_e192`, `AesGcmKenc192.renv_of_e192`, `AesGcmKenc192.run_mid_e192`, `AesGcmKenc192.run_s7_e192`, `AesGcmKenc192.seg_ghash_e192`, `AesGcmKenc192.si_c_e192`, `AesGcmKenc192.tail_run_fix_e192`, `AesGcmKenc192.y_block_e192` and `AesGcmKenc192.y_length_e192`; the proofs of `AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2`, `AesGcmKdec.ctr_bytes_e192`, `AesGcmKenc192.RdT.perm_e192`, `AesGcmKenc192.Rd.perm_e192`, `AesGcmKenc192.Sim.cons_e192`, `AesGcmKenc192.Sim.nil_e192`, `AesGcmKenc192.Wr.perm_e192`, `AesGcmKenc192.acc_step_e192`, `AesGcmKenc192.aes12_gctr_e192`, `AesGcmKenc192_after_loop_e192`, `AesGcmKenc192_ctrBlk_bytes_e192`, `AesGcmKenc192.fr_xi_block_e192`, `AesGcmKenc192.ghash_acc_e192`, `AesGcmKenc192.one_ldp_off_e192`, `AesGcmKenc192.one_ldp_post_e192`, `AesGcmKenc192.one_ldr_off_e192`, `AesGcmKenc192.one_ldrd_off_e192`, `AesGcmKenc192.one_pure_e192`, `AesGcmKenc192.one_stp_post_e192`, `AesGcmKenc192.rel_self_e192`, `AesGcmKenc192.renv_of_e192`, `AesGcmKenc192.seg_ghash_e192`, `AesGcmKenc192.si_c_e192`, `AesGcmKenc192.y_block_e192` and `AesGcmKenc192.y_length_e192`.
-- source:
--   the submitter, written with Claude (batches q487, q499 of the mission; stepping library shared with the mission's other proofs), Machine-code proof of the AArch64 encrypt kernel unroll8_eor3_aes_gcm_enc_192_kernel (Debian OpenSSL 3.5.9 libcrypto.a) against its AES-GCM bulk contract kernelSpecNoWrap 24 true; after the milestone AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2 of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM functional correctness; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmKencC192.Fw_Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

/-! ## Writing -/

end AesGcmFw
end

section
-- module Solutions.AesGcmKencC192.Fw_MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

end AesGcmFw
end

section
-- module Solutions.AesGcmKencC192.Fw_Exec
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

def Reach (p : Program) (s : State) (Q : State → Prop) : Prop := ∃ sf, Steps p s sf ∧ Q sf

/-! ## Loops -/

end AesGcmFw
end

section
-- module Solutions.AesGcmKencC192.Fw_Program
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmLib.program pl ex

/-! ## The environment -/

/-! ## Hooks -/

/-! ## Fetch -/

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

/-! ## Function addresses -/

end AesGcmFw
end

section
-- module Solutions.AesGcmKencC192.Fw_Call
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's data objects (`dataInit`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian VerifiedLibraries.Musl

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)

/-! ## Calls -/

/-! ## Hooks -/

end AesGcmFw
end

section
-- module Solutions.AesGcmKencC192.Fw_Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

/-- `REV64 Vd.16B`. -/
def rev64 (v : BitVec 128) : BitVec 128 := revD (v.extractLsb' 64 64) ++ revD (v.truncate 64)

end AesGcmFw
end

section
-- module Solutions.AesGcmKencC192.Ghash_Field
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian AesGcmFw
open Polynomial


noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

noncomputable def poly {n : ℕ} (v : BitVec n) : (ZMod 2)[X] := polyOf v.getLsbD n

/-- The field element of a block (SP 800-38D bit order: `x_0` is the msb). -/
noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

noncomputable def Pgcm : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1

def Rc : BitVec 128 := 0xe1#128 <<< 120

def vstep (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ Rc else v >>> 1

noncomputable abbrev ι := AdjoinRoot.mk Pgcm

/-! ## twist -/


/-! ## injectivity -/


/-! ## The code side -/


def c64 : BitVec 64 := 0xc200000000000000#64


end AesGcmGh
end

section
-- module Solutions.AesGcmKencC192.Ghash_Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmFw

/-! ## `polyMul` -/

/-! ## `montReduce` is linear -/

/-! ## The Karatsuba form of a 256-bit product -/

/-- The 256-bit value with low product `L`, high product `H` and middle product `M`. -/
def K (L H M : BitVec 128) : BitVec 256 :=
  (hi H ++ (lo H ^^^ hi (M ^^^ L ^^^ H))) ++ ((hi L ^^^ lo (M ^^^ L ^^^ H)) ++ lo L)

/-! ## The field -/

/-! ## Products against the twisted table -/

/-! ## GHASH -/

/-- `GHASH` continued from `Y` over the blocks `cs`. -/
def G (H : BitVec 128) (Y : BitVec 128) (cs : List (BitVec 128)) : BitVec 128 :=
  cs.foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H) Y

end AesGcmGh
end

section
-- module Solutions.AesGcmKencC192.Kdec_Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-- The bytes of a 32-bit word in the other order. -/
def bswap32 (w : BitVec 32) : BitVec 32 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8

/-- `REV32 .16b`: the bytes of each 32-bit lane reversed. -/
def rev32q (v : BitVec 128) : BitVec 128 :=
  bswap32 (v.extractLsb' 96 32) ++ bswap32 (v.extractLsb' 64 32) ++ bswap32 (v.extractLsb' 32 32) ++
    bswap32 (v.extractLsb' 0 32)

/-- `ADD .4s` with a vector whose only nonzero lane is the top one, holding `i`. -/
def addTop (i : BitVec 32) (w : BitVec 128) : BitVec 128 :=
  (w.extractLsb' 96 32 + i) ++ w.extractLsb' 0 96

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

/-- `Σ c_j • H^(len − j)`: the one-reduction sum of the aggregated GHASH. -/
def aggSum (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => Sp80038D.mul c (hpow H (cs.length + 1)) ^^^ aggSum H cs

end AesGcmKdec
end

section
-- module Solutions.AesGcmKencC192.Kdec_Aes
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmKdec

open Arm64 AesGcmDebian Fips197

/-- `AESE`'s byte permutation (ShiftRows). -/
def aesePerm (j : Nat) : Nat := [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11].getD j 0

/-- Byte `j` of `AESMC n` (`MixColumns`), in the semantics' XOR order. -/
def mcByte (n : BitVec 128) (j : Nat) : BitVec 8 :=
  let b (k : Nat) : BitVec 8 := n.extractLsb' (8 * (4 * (j / 4) + k)) 8
  match j % 4 with
  | 0 => xtimes (b 0) ^^^ (xtimes (b 1) ^^^ b 1) ^^^ b 2 ^^^ b 3
  | 1 => b 0 ^^^ xtimes (b 1) ^^^ (xtimes (b 2) ^^^ b 2) ^^^ b 3
  | 2 => b 0 ^^^ b 1 ^^^ xtimes (b 2) ^^^ (xtimes (b 3) ^^^ b 3)
  | _ => (xtimes (b 0) ^^^ b 0) ^^^ b 1 ^^^ b 2 ^^^ xtimes (b 3)


/-! ## On byte lists -/

/-- The 16 bytes of a vector register, in memory order. -/
abbrev L16 (v : BitVec 128) : List (BitVec 8) := leBytes 16 v


/-! ## The cipher -/

/-- The register `v2` after `j` full rounds (`AESE` then `AESMC` with round key `K i`). -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => evalAesOp .AESMC (evalAesOp .AESE (wst K p j) (K j)) (evalAesOp .AESE (wst K p j) (K j))

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmKencC192.Kdec_Agg
/-! # The eight-block GHASH of the unroll8 kernels

The kernels hold a block in a vector register with the halves swapped relative to `blockOfBytes`;
their three accumulators are, in terms of the blocks `x_j` and twisted powers `t_j`, `L = ⊕ lo x_j ⊗ lo t_j`
(register `v17`), `H = ⊕ hi x_j ⊗ hi t_j` (`v19`) and `M = ⊕ (kara x_j) ⊗ (kara t_j)` (`v18`).
`red8` is the reduction at `+0xad8 … +0xbbc` of the 128-bit kernel (and its copies). -/

namespace AesGcmKdec

open AesGcmDebian AesGcmFw AesGcmGh Sp80038D

/-- `EXT #8` of a register with itself: the halves swapped. -/
def swap64 (v : BitVec 128) : BitVec 128 := lo v ++ hi v

/-- The reduction of the kernels: two `PMULL`s by `0xc2 << 56`, two `EXT`s, `EOR3`s. -/
def red8 (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) c64 ^^^ swap64 L
  H ^^^ pm (lo b) c64 ^^^ swap64 b

/-- The accumulators over a list of blocks, each paired with the table power it is multiplied by:
the head with `H^len`, the last with `H^1`. -/
def accL (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (twist (hpow H (cs.length + 1)))) ^^^ accL H cs
def accH (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (twist (hpow H (cs.length + 1)))) ^^^ accH H cs
def accM (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c)
      (lo (twist (hpow H (cs.length + 1))) ^^^ hi (twist (hpow H (cs.length + 1)))) ^^^
      accM H cs

end AesGcmKdec
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

def isMem : Instr → Bool
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .simdLdSt1Multi .. => true
  | _ => false

/-- The successful branch of a memory instruction; any other instruction runs as it is. -/
def eff (i : Instr) (s : State) : State :=
  match i with
  | .ldpSimd sz vt1 vt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeVReg128 vt1
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
      (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + stepBytes sz))).advancePC
  | .stpSimd sz vt1 vt2 addr =>
    (wbk (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized sz
      ((evalAddrMode s addr).1 + stepBytes sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC
  | .ldrSimd sz vt addr =>
    ((wbk s (evalAddrMode s addr).2).writeVReg128 vt
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC
  | .strSimd sz vt addr =>
    (wbk (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
      (evalAddrMode s addr).2).advancePC
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let sz := SimdMemSize.ofQ q
    let ea := s.readReg64 rn
    let total := nregs * sz.bytes
    let finish (s' : State) : State :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
        (s'.writeReg64 rn (ea + inc)).advancePC
      else s'.advancePC
    if isLoad then finish (simdLoadRegs sz s.mem nregs vt ea s)
    else finish (s.setMem (simdStoreRegs sz s.readVReg128 nregs vt ea s.mem))
  | i => execInstWithSvc id i s

/-- The accesses of `i` in `s` are permitted. -/
def Ok (i : Instr) (s : State) : Prop :=
  match i with
  | .ldpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .stpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .ldrSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | .strSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _ =>
    checkRegSPAligned s rn = true ∧
      (if isLoad then s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
       else s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
  | _ => True

/-- What every instruction of a block satisfies. -/
def Good (i : Instr) : Prop :=
  ∀ (svc : State → State) (s : State), Ok i s →
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64

/-! ## `Good` per instruction shape -/


/-! ## Permissions survive stores -/

/-- `m'` permits every access that `m` permits. -/
def Mono (m m' : Memory) : Prop :=
  ∀ a n, (m.canRead a n = true → m'.canRead a n = true) ∧
    (m.canWrite a n = true → m'.canWrite a n = true)

/-- The state after running a block. -/
def runI (is : List Instr) (s : State) : State := is.foldl (fun s i => eff i s) s

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

structure Acc where
  base : Option (BitVec 5)
  off : Nat
  len : Nat
  wr : Bool

def baseVal (s : State) : Option (BitVec 5) → BitVec 64
  | some n => s.regs.regs n
  | none => s.sp

def Perm0 (s0 : State) (a : Acc) : Prop :=
  if a.wr then s0.mem.canWrite (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true
  else s0.mem.canRead (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true

/-- `s` relates to the entry state `s0`: base register `n ∈ B` has advanced by `d n`. -/
structure Rel (B : List (BitVec 5)) (s0 : State) (d : BitVec 5 → Nat) (s : State) : Prop where
  regs : ∀ n ∈ B, s.regs.regs n = s0.regs.regs n + BitVec.ofNat 64 (d n)
  sp : s.sp = s0.sp
  al : s.spAligned = true
  mono : Mono s0.mem s.mem

def One (B : List (BitVec 5)) (i : Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) → Ok i s ∧ Rel B s0 d' (eff i s)

def Sim (B : List (BitVec 5)) : List Instr → (BitVec 5 → Nat) → (BitVec 5 → Nat) → List Acc → Prop
  | [], d, d', acc => d = d' ∧ acc = []
  | i :: is, d, d', acc => ∃ d1 a1 a2, One B i d d1 a1 ∧ Sim B is d1 d' a2 ∧ acc = a1 ++ a2

/-- The `n` bytes at `b` may be read. -/
def Rd (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canRead (b + BitVec.ofNat 64 k) len = true

/-- The `n` bytes at `b` may be written. -/
def Wr (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canWrite (b + BitVec.ofNat 64 k) len = true

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_BodyChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iBody : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x15#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1a#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x19#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1a#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1a#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1a#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x17#5 0x03#5 0x17#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1a#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x16#5 0x03#5 0x16#5 0x01#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1a#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x14#5 0x03#5 0x14#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1a#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1a#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x19#5 0x03#5 0x19#5 0x03#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 AesGcmFw

def aese (k x : BitVec 128) : BitVec 128 := evalAesOp .AESE x k
def mc (y : BitVec 128) : BitVec 128 := evalAesOp .AESMC y y
/-- One full round: `AESE` then `AESMC`. -/
def rnd (k x : BitVec 128) : BitVec 128 := mc (aese k x)
def pmull (a b : BitVec 128) : BitVec 128 := evalPmull false true a b
def pmull2 (a b : BitVec 128) : BitVec 128 := evalPmull true true a b
/-- `REV32 .16b`. -/
def rev32s (vn : BitVec 128) : BitVec 128 :=
  let esize := 8 <<< (0#2).toNat
  let subLanes := 32 / esize
  let revWord (w : BitVec 32) : BitVec 32 := Id.run do
    let mut acc : BitVec 32 := 0#32
    let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
    for i in [0:subLanes] do
      let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
      acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    return acc
  let w0 := revWord (vn.extractLsb' 0 32)
  let w1 := revWord (vn.extractLsb' 32 32)
  let w2 := revWord (vn.extractLsb' 64 32)
  let w3 := revWord (vn.extractLsb' 96 32)
  w3 ++ w2 ++ w1 ++ w0
/-- `ADD .4s`. -/
def add4s (vn vm : BitVec 128) : BitVec 128 := zipSimdLanes true 32 vn vm (fun a b => a + b)
/-- `EXT #8`. -/
def ext8 (vn vm : BitVec 128) : BitVec 128 := ((vm ++ vn) >>> (8 * 8)).truncate 128
/-- `TRN1`/`TRN2 .2d` (`part` = 0, 1). -/
def trn (part : Nat) (vn vm : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for p in [0:1] do
      acc := acc ||| (getSimdLane vn 64 (2 * p + part) <<< ((2 * p) * 64))
      acc := acc ||| (getSimdLane vm 64 (2 * p + part) <<< ((2 * p + 1) * 64))
    return acc

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Sym
/-! # A symbolic executor for straight-line segments

`run` interprets a list of instructions on expressions (`E`, `A`, `M`) for the registers and the
memory; `sound` says the expressions denote what `runI` computes from the entry state.  Equations
`(run is init).map … = some …` are closed, so `decide +kernel` checks them without any
unification of machine states. -/

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 AesGcmFw

/-- 64-bit values: addresses. -/
inductive A where
  | reg (n : BitVec 5)
  | add (a : A) (off : BitVec 64)
  deriving DecidableEq

mutual
/-- 128-bit values. -/
inductive E where
  | v (j : BitVec 5)
  | aese (k x : E)
  | mc (y : E)
  | pmull (a b : E)
  | pmull2 (a b : E)
  | xor (a b : E)
  | xor3 (a b c : E)
  | or (a b : E)
  | add4s (a b : E)
  | rev64 (a : E)
  | rev32 (a : E)
  | ext8 (a b : E)
  | trn (p : Nat) (a b : E)
  | q (m : M) (a : A)
  | d (m : M) (a : A)
/-- Memories. -/
inductive M where
  | init
  | w128 (m : M) (a : A) (v : E)
end

def A.den (s : State) : A → BitVec 64
  | .reg n => s.regs.regs n
  | .add a off => a.den s + off

mutual
def E.den (s : State) : E → BitVec 128
  | .v j => s.vregs.regs j
  | .aese k x => AesGcmKenc192.aese (k.den s) (x.den s)
  | .mc y => AesGcmKenc192.mc (y.den s)
  | .pmull a b => AesGcmKenc192.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmKenc192.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .add4s a b => AesGcmKenc192.add4s (a.den s) (b.den s)
  | .rev64 a => AesGcmFw.rev64 (a.den s)
  | .rev32 a => AesGcmKenc192.rev32s (a.den s)
  | .ext8 a b => AesGcmKenc192.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmKenc192.trn p (a.den s) (b.den s)
  | .q m a => (m.den s).read128 (a.den s)
  | .d m a => (m.den s).readSimdSized .D64 (a.den s)
def M.den (s : State) : M → Memory
  | .init => s.mem
  | .w128 m a v => (m.den s).write128 (a.den s) (v.den s)
end

structure SSt where
  v : BitVec 5 → E
  x : BitVec 5 → A
  m : M
  /-- operands of the last `SUBS`, if any -/
  f : Option (A × A)

def init : SSt := ⟨.v, .reg, .init, none⟩

def flagsDen (s : State) : Option (A × A) → PState
  | none => s.pstate
  | some (a, b) => (AddWithCarry64 (a.den s) (~~~(b.den s)) true).2

def SSt.setV (σ : SSt) (d : BitVec 5) (e : E) : SSt := { σ with v := upd σ.v d e }
def SSt.setX (σ : SSt) (n : BitVec 5) (a : A) : SSt := { σ with x := upd σ.x n a }

/-- One instruction; `none` on a shape that is not supported. -/
def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .aes .AESE d n => some (σ.setV d (.aese (σ.v n) (σ.v d)))
  | .aes .AESMC d n => if d = n then some (σ.setV d (.mc (σ.v n))) else none
  | .simdPmull false true m n d => some (σ.setV d (.pmull (σ.v n) (σ.v m)))
  | .simdPmull true true m n d => some (σ.setV d (.pmull2 (σ.v n) (σ.v m)))
  | .cryptoSha3FourReg false m a n d => some (σ.setV d (.xor3 (σ.v n) (σ.v m) (σ.v a)))
  | .simdThreeSame true true 0#2 m 3#5 n d => some (σ.setV d (.xor (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 3#5 n d => some (σ.setV d (.or (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 16#5 n d => some (σ.setV d (.add4s (σ.v n) (σ.v m)))
  | .simdTwoRegMisc true false 0#2 0#5 n d => some (σ.setV d (.rev64 (σ.v n)))
  | .simdTwoRegMisc true true 0#2 0#5 n d => some (σ.setV d (.rev32 (σ.v n)))
  | .simdExt true m 8#4 n d => some (σ.setV d (.ext8 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 2#3 n d => some (σ.setV d (.trn 0 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 6#3 n d => some (σ.setV d (.trn 1 (σ.v n) (σ.v m)))
  | .ldrSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (.add (σ.x n) off)))
  | .ldrSimd .D64 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.d σ.m (.add (σ.x n) off)))
  | .ldpSimd .Q128 a b (.Offset (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setV a (.q σ.m (.add (σ.x n) off))).setV b (.q σ.m (.add (.add (σ.x n) off) 16#64)))
  | .ldpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) off)).setV a (.q σ.m (σ.x n))).setV b
        (.q σ.m (.add (σ.x n) 16#64)))
  | .stpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v b) }).setX n
        (.add (σ.x n) off))
  | .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0 =>
    if n = 31#5 ∨ k = 31#5 then none else some { σ with f := some (σ.x n, σ.x k) }
  | _ => none

def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => (sstep i σ).bind (run is)

structure Agree (s0 s : State) (σ : SSt) : Prop where
  v : ∀ j, s.vregs.regs j = (σ.v j).den s0
  x : ∀ n, s.regs.regs n = (σ.x n).den s0
  m : s.mem = σ.m.den s0
  f : s.pstate = flagsDen s0 σ.f

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_BodyRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Body`
(function offsets 0x414 to 0x8fc) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.BodySeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192

def sym : SSt := (run iBody init).getD init

end AesGcmKenc192.BodySeg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_BodyMath
/-! # The main loop body of the 192-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- Round key `i`. -/
def rk (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * i))
/-- The state after `j` full rounds. -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => rnd (K j) (wst K p j)
/-- AES-192 as the kernel computes it. -/
def aes12 (K : Nat → BitVec 128) (p : BitVec 128) : BitVec 128 := aese (K 11) (wst K p 11) ^^^ K 12
/-- `v30` advanced `n` times by `v31`. -/
def ctrN (s : State) : Nat → BitVec 128
  | 0 => s.vregs.regs 30#5
  | n + 1 => add4s (ctrN s n) (s.vregs.regs 31#5)
/-- The counter block built from `ctrN s n`. -/
def ctr (s : State) (n : Nat) : BitVec 128 := rev32s (ctrN s n)
/-- Input block `i`. -/
def pt (s : State) (i : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * i))
/-- The counter block used for block `i` of this iteration. -/
def cb (s : State) (i : Nat) : BitVec 128 :=
  if i < 5 then s.vregs.regs (BitVec.ofNat 5 i) else ctr s (i - 5)
/-- Output block `i`. -/
def ct (s : State) (i : Nat) : BitVec 128 := pt s i ^^^ aes12 (rk s) (cb s i)

/-! ## GHASH -/

def swap64 (v : BitVec 128) : BitVec 128 := lo v ++ hi v
/-- `Σ lo c ⊗ lo t` over pairs (block, table entry). -/
def accL : List (BitVec 128 × BitVec 128) → BitVec 128
  | [] => 0
  | p :: ps => pm (lo p.1) (lo p.2) ^^^ accL ps
def accH : List (BitVec 128 × BitVec 128) → BitVec 128
  | [] => 0
  | p :: ps => pm (hi p.1) (hi p.2) ^^^ accH ps
/-- The Karatsuba middle sum over pairs (block, middle table half). -/
def accM : List (BitVec 128 × BitVec 64) → BitVec 128
  | [] => 0
  | p :: ps => pm (lo p.1 ^^^ hi p.1) p.2 ^^^ accM ps
/-- The reduction (`AesGcmKdec.red8` for `k = 0xc2 << 56`). -/
def red8 (k : BitVec 64) (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) k ^^^ swap64 L
  H ^^^ pm (lo b) k ^^^ swap64 b

/-- The table entry at offset `o` from `x3`. -/
def tab (s : State) (o : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o)
/-- The block held by `v(8+j)`. -/
def blk (s : State) (j : Nat) : BitVec 128 := swap64 (AesGcmFw.rev64 (s.vregs.regs (BitVec.ofNat 5 (8 + j))))
/-- The eight blocks, the first one absorbing the accumulator `v19`. -/
def blk' (s : State) (j : Nat) : BitVec 128 := if j = 0 then s.vregs.regs 19#5 ^^^ blk s 0 else blk s j
def powOff : List Nat := [208, 176, 160, 128, 112, 80, 64, 32]
def pows (s : State) : List (BitVec 128 × BitVec 128) :=
  powOff.zipIdx.map fun p => (blk' s p.2, tab s p.1)
def mids (s : State) : List (BitVec 128 × BitVec 64) :=
  [(blk' s 0, hi (tab s 192)), (blk' s 1, lo (tab s 192)), (blk' s 2, hi (tab s 144)),
   (blk' s 3, lo (tab s 144)), (blk' s 4, hi (tab s 96)), (blk' s 5, lo (tab s 96)),
   (blk' s 6, hi (tab s 48)), (blk' s 7, lo (tab s 48))]
/-- The reduction constant loaded from `x10`. -/
def redc (s : State) : BitVec 64 := lo (s.mem.readSimdSized .D64 (s.regs.regs 10#5))

/-- The first block as the kernel holds it. -/
def x0 (s : State) : BitVec 128 :=
  AesGcmFw.rev64 (s.vregs.regs 8#5) ^^^ ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)
def kL (s : State) : BitVec 128 :=
  pmull2 (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kH (s : State) : BitVec 128 :=
  pmull (x0 s) (ext8 (tab s 208) (tab s 208)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (tab s 176) (tab s 176)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (tab s 160) (tab s 160)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (tab s 128) (tab s 128)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (tab s 112) (tab s 112)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (tab s 80) (tab s 80)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (tab s 64) (tab s 64)) ^^^
    pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (tab s 32) (tab s 32))
def kM (s : State) : BitVec 128 :=
  pmull2 (trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (x0 s) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (x0 s)) (tab s 192) ^^^
    pmull (trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull2 (trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) (tab s 144) ^^^
    pmull (trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull2 (trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) (tab s 96) ^^^
    pmull (trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) (tab s 48) ^^^
    pmull2 (trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)) ^^^ trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) (tab s 48)

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iCasc1 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x060#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x02#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x12#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKenc192.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKenc192

namespace T

open Arm64 AesGcmFw

/-- 64-bit values. -/
inductive A where
  | reg (n : BitVec 5)
  | sp
  | lit (v : BitVec 64)
  | add (a : A) (off : BitVec 64)
  | addr (a b : A)
  | sub (a b : A)
  | and (a b : A)
  | lsr (a : A) (k : Nat)
  | lsrv (a b : A)
  | csel (c : CondCode) (x y a b : A)
  deriving DecidableEq

mutual
/-- 128-bit values. -/
inductive E where
  | v (j : BitVec 5)
  | zero
  | aese (k x : E)
  | mc (y : E)
  | pmull (a b : E)
  | pmull2 (a b : E)
  | xor (a b : E)
  | xor8 (a b : E)
  | xor3 (a b c : E)
  | or (a b : E)
  | and (a b : E)
  | bif (d n m : E)
  | add4s (a b : E)
  | sub4s (a b : E)
  | rev64 (a : E)
  | rev32 (a : E)
  | ext8 (a b : E)
  | trn (p : Nat) (a b : E)
  | insX (i : Nat) (x : A) (d : E)
  | insE (i j : Nat) (n d : E)
  | q (m : M) (a : A)
  | d (m : M) (a : A)
/-- Memories. -/
inductive M where
  | init
  | w128 (m : M) (a : A) (v : E)
end

deriving instance DecidableEq for E, M

structure SSt where
  v : BitVec 5 → E
  x : BitVec 5 → A
  m : M
  /-- operands of the last `SUBS`, if any -/
  f : Option (A × A)

def init : SSt := ⟨.v, .reg, .init, none⟩

def SSt.setV (σ : SSt) (d : BitVec 5) (e : E) : SSt := { σ with v := upd σ.v d e }
def SSt.setX (σ : SSt) (n : BitVec 5) (a : A) : SSt := { σ with x := upd σ.x n a }

/-- One instruction; `none` on a shape that is not supported. -/
def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .aes .AESE d n => some (σ.setV d (.aese (σ.v n) (σ.v d)))
  | .aes .AESMC d n => if d = n then some (σ.setV d (.mc (σ.v n))) else none
  | .simdPmull false true m n d => some (σ.setV d (.pmull (σ.v n) (σ.v m)))
  | .simdPmull true true m n d => some (σ.setV d (.pmull2 (σ.v n) (σ.v m)))
  | .cryptoSha3FourReg false m a n d => some (σ.setV d (.xor3 (σ.v n) (σ.v m) (σ.v a)))
  | .simdThreeSame true true 0#2 m 3#5 n d => some (σ.setV d (.xor (σ.v n) (σ.v m)))
  | .simdThreeSame false true 0#2 m 3#5 n d => some (σ.setV d (.xor8 (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 3#5 n d => some (σ.setV d (.or (σ.v n) (σ.v m)))
  | .simdThreeSame true false 0#2 m 3#5 n d => some (σ.setV d (.and (σ.v n) (σ.v m)))
  | .simdThreeSame true true 3#2 m 3#5 n d => some (σ.setV d (.bif (σ.v d) (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 16#5 n d => some (σ.setV d (.add4s (σ.v n) (σ.v m)))
  | .simdThreeSame true true 2#2 m 16#5 n d => some (σ.setV d (.sub4s (σ.v n) (σ.v m)))
  | .simdTwoRegMisc true false 0#2 0#5 n d => some (σ.setV d (.rev64 (σ.v n)))
  | .simdTwoRegMisc true true 0#2 0#5 n d => some (σ.setV d (.rev32 (σ.v n)))
  | .simdExt true m 8#4 n d => some (σ.setV d (.ext8 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 2#3 n d => some (σ.setV d (.trn 0 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 6#3 n d => some (σ.setV d (.trn 1 (σ.v n) (σ.v m)))
  | .simdImmShift true false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdImmShift false false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdInsDup true false 24#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 1 (σ.x n) (σ.v d)))
  | .simdInsDup true false 8#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 0 (σ.x n) (σ.v d)))
  | .simdInsDup true true 8#5 8#4 n d => some (σ.setV d (.insE 0 1 (σ.v n) (σ.v d)))
  | .simdInsDup true true 24#5 0#4 n d => some (σ.setV d (.insE 1 0 (σ.v n) (σ.v d)))
  | .ldrSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (.add (σ.x n) off)))
  | .ldrSimd .D64 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.d σ.m (.add (σ.x n) off)))
  | .ldrSimd .Q128 t (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setX n (.add (σ.x n) off)).setV t (.q σ.m (σ.x n)))
  | .strSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (.add (σ.x n) off) (σ.v t) }
  | .ldpSimd .Q128 a b (.Offset (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setV a (.q σ.m (.add (σ.x n) off))).setV b (.q σ.m (.add (.add (σ.x n) off) 16#64)))
  | .ldpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) off)).setV a (.q σ.m (σ.x n))).setV b
        (.q σ.m (.add (σ.x n) 16#64)))
  | .stpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v b) }).setX n
        (.add (σ.x n) off))
  | .simdLdSt1Multi true true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (σ.x n)))
  | .simdLdSt1Multi false true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (σ.x n) (σ.v t) }
  | .simdLdSt1Multi false true _ 1 (.gpr n) true 31#5 t =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 σ.m (σ.x n) (σ.v t) }).setX n (.add (σ.x n) 16#64))
  | .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0 =>
    if n = 31#5 ∨ k = 31#5 then none else some { σ with f := some (σ.x n, σ.x k) }
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.addr (σ.x n) (σ.x k)))
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR 3 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      some (σ.setX d (.addr (σ.x n) (.lsr (σ.x k) 3)))
  | .addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (σ.x n) (σ.x k)))
  | .addSubShift .W64 .SUB (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (.lit 0#64) (σ.x k)))
  | .addSubImm .W64 .SUBS .xzr (.gpr n) imm false =>
    if n = 31#5 then none else some { σ with f := some (σ.x n, .lit (imm.zeroExtend 64)) }
  | .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else
      some (σ.setX d (.sub (σ.x n) (.lit (imm.zeroExtend 64))))
  | .addSubImm .W64 .ADD (.gpr d) .sp imm false =>
    if d = 31#5 then none else some (σ.setX d (.add .sp (imm.zeroExtend 64)))
  | .logicalImm .W64 .AND (.gpr d) (.gpr n) mask =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.and (σ.x n) (.lit mask)))
  | .logicalShift .W64 .ORR (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (σ.x k))
  | .logicalShift .W64 .ORN (.gpr d) .xzr .xzr .LSL 0 =>
    if d = 31#5 then none else some (σ.setX d (.lit (~~~(0#64))))
  | .moveWide .W64 .MOVZ (.gpr d) imm k =>
    if d = 31#5 then none else some (σ.setX d (.lit ((imm.zeroExtend 64) <<< k)))
  | .dataProc2 .W64 .LSRV (.gpr d) (.gpr n) (.gpr k) =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.lsrv (σ.x n) (σ.x k)))
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (σ.x k)))
      | none => none
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) .xzr c =>
    if d = 31#5 ∨ n = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (.lit 0#64)))
      | none => none
  | _ => none

def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => (sstep i σ).bind (run is)

end T
end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc1`
(function offsets 0xda4 to 0xdd0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Casc1Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iCasc1 T.init).getD T.init

end AesGcmKenc192.Casc1Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wCasc2 : List (BitVec 32) := [1319509191#32, 4043391167#32, 1319443622#32, 1319378053#32, 1319312484#32, 1319181347#32, 1858045918#32]
def iCasc2 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x050#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x03#5 0x03#5 0x03#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc2`
(function offsets 0xdd4 to 0xdf0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Casc2Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iCasc2 T.init).getD T.init

end AesGcmKenc192.Casc2Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wCasc3 : List (BitVec 32) := [4043374783#32, 1858045918#32, 1319509191#32, 1319443622#32, 1319378053#32, 1319181348#32]
def iCasc3 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x040#12 false) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x04#5 0x03#5 0x04#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x04#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc3`
(function offsets 0xdf4 to 0xe0c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Casc3Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iCasc3 T.init).getD T.init

end AesGcmKenc192.Casc3Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wCasc4 : List (BitVec 32) := [1319509191#32, 1319443622#32, 1319181349#32, 1858045918#32, 4043358399#32]
def iCasc4 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x05#5 0x03#5 0x05#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x030#12 false) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc4`
(function offsets 0xe10 to 0xe24) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Casc4Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iCasc4 T.init).getD T.init

end AesGcmKenc192.Casc4Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def wCasc5 : List (BitVec 32) := [1319509191#32, 1319181350#32, 1858045918#32, 1035999352#32, 4043342015#32]
def iCasc5 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x06#5 0x03#5 0x06#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc5`
(function offsets 0xe28 to 0xe3c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Casc5Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iCasc5 T.init).getD T.init

end AesGcmKenc192.Casc5Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iCasc6 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x010#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x07#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc6`
(function offsets 0xe40 to 0xe4c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Casc6Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iCasc6 T.init).getD T.init

end AesGcmKenc192.Casc6Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc7Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iCasc7 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Casc7Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc7`
(function offsets 0xe50 to 0xe58) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Casc7Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iCasc7 T.init).getD T.init

end AesGcmKenc192.Casc7Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_FinChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iFin : List Instr :=
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x09#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_FinS
/-! Generated by `gen_kl/fin_compact.py`: the facts of `FinRegs.lean` the proof uses (`sym`, `agree`,
`sym_x0`, `out_x0`), with `sym.m` stated through named shared subterms (`c<i>`), so that the module stays small. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192.FinSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iFin T.init).getD T.init

def c0 : T.A := (.and (.sub (.lit (0#64)) (.sub (.and (.reg 1#5) (.lit (0x000000000000007f#64))) (.lit ((0x080#12).zeroExtend 64)))) (.lit (0x000000000000007f#64)))

def c1 : T.A := (.lsrv (.lit (~~~(0#64))) c0)

def c2 : T.E := (.insX 0 (.csel .LT c0 (.lit ((0x040#12).zeroExtend 64)) (.lit (~~~(0#64))) c1) (.insX 1 (.csel .LT c0 (.lit ((0x040#12).zeroExtend 64)) c1 (.lit (0#64))) (.v 0#5)))

def c3 : T.E := (.and (.v 9#5) c2)

def c4 : T.M := (.w128 .init (.reg 2#5) (.bif c3 (.q .init (.reg 2#5)) c2))

def c5 : T.E := (.xor (.rev64 c3) (.v 16#5))

def c6 : T.E := (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))

def c7 : T.E := (.xor (.v 19#5) (.pmull c5 c6))

def c8 : T.E := (.xor (.v 17#5) (.pmull2 c5 c6))

def c9 : T.E := (.d c4 (.add (.reg 10#5) 0x0000000000000000#64))

def c10 : T.E := (.xor3 (.xor3 (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 c5 (.v 16#5)) c5) (.v 21#5))) c8 c7) (.pmull c8 c9) (.ext8 c8 c8))

def c11 : T.E := (.xor3 c7 (.pmull c10 c9) (.ext8 c10 c10))


end AesGcmKenc192.FinSeg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TailChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iTail : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_LoopChain
/-! # `chainBody` / `chainTail` with the table readable only at `[x3 + 32, x3 + 224)`

The contract owns `Xi` (16 bytes) and the table from `Xi + 32`; the 16 bytes between are not
owned, and neither segment reads them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-- The bytes `[b + 32, b + 224)` may be read. -/
def RdT (m : Memory) (b : BitVec 64) : Prop :=
  ∀ k len : Nat, 32 ≤ k → k + len ≤ 224 → m.canRead (b + BitVec.ofNat 64 k) len = true


end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TailRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Tail`
(function offsets 0x900 to 0xd6c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.TailSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192

def sym : SSt := (run iTail init).getD init

end AesGcmKenc192.TailSeg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes12` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-! ## The counter -/

/-- `v31`: one in the top lane. -/
def oneTop : BitVec 128 := 1#32 ++ 0#96

/-- The raw counter (`v30` form) of message block `j`, `c0` being the register loaded from `ivec`. -/
def rawCtr (c0 : BitVec 128) (j : Nat) : BitVec 128 :=
  AesGcmKdec.addTop (BitVec.ofNat 32 j) (AesGcmKdec.rev32q c0)
/-- The counter block of message block `j`, as a register. -/
def ctrBlk (c0 : BitVec 128) (j : Nat) : BitVec 128 := rev32s (rawCtr c0 j)

/-! ## The cipher -/

/-- The round keys `K` hold the key schedule of `key`. -/
def KeysOk (key : List (BitVec 8)) (K : Nat → BitVec 128) : Prop :=
  ∀ j, j ≤ 12 → leBytes 16 (K j) = ((expandedKey key).drop (16 * j)).take 16

/-! ## The table -/

/-- The table values the segments read, by offset from `x3 = Xi`. -/
structure TabOk (H : BitVec 128) (T : Nat → BitVec 128) : Prop where
  p1 : T 32 = twist (hpow H 1)
  k12 : T 48 = kara (twist (hpow H 2)) ++ kara (twist (hpow H 1))
  p2 : T 64 = twist (hpow H 2)
  p3 : T 80 = twist (hpow H 3)
  k34 : T 96 = kara (twist (hpow H 4)) ++ kara (twist (hpow H 3))
  p4 : T 112 = twist (hpow H 4)
  p5 : T 128 = twist (hpow H 5)
  k56 : T 144 = kara (twist (hpow H 6)) ++ kara (twist (hpow H 5))
  p6 : T 160 = twist (hpow H 6)
  p7 : T 176 = twist (hpow H 7)
  k78 : T 192 = kara (twist (hpow H 8)) ++ kara (twist (hpow H 7))
  p8 : T 208 = twist (hpow H 8)

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw

structure WOk (m0 m : Memory) : Prop where
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_LoopInv
/-! # The invariant of the main loop of the 192-bit encrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks encrypted and written, the last eight of them still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-- Offset of the kernel in the text block. -/
def fnOff : Nat := 39728

structure LG where
  inp : BitVec 64
  out : BitVec 64
  xiP : BitVec 64
  keyP : BitVec 64
  cP : BitVec 64
  /-- number of blocks -/
  N : Nat
  key : List (BitVec 8)
  ks : List (BitVec 8)
  x : List (BitVec 8)
  H : BitVec 128
  xi : List (BitVec 8)
  ivb : List (BitVec 8)
  /-- the register loaded from `ivec` -/
  c0 : BitVec 128
  /-- registers and `sp` at the loop (only `x0`, `x2` change) -/
  r0 : BitVec 5 → BitVec 64
  sp0 : BitVec 64

/-- The output of the whole call. -/
def LG.y (g : LG) : List (BitVec 8) := gctr g.key (blockOfBytes g.ivb) g.x
/-- Number of eight-block batches before the tail. -/
def LG.B (g : LG) : Nat := (g.N - 1) / 8
/-- GHASH after the first `j` output blocks. -/
def LG.acc (g : LG) (j : Nat) : BitVec 128 :=
  G g.H (blockOfBytes g.xi) ((chunks16 (g.y.take (16 * j))).map blockOfBytes)

/-- The range `[a, a + n)` does not meet the output. -/
def LG.Disj (g : LG) (a : BitVec 64) (i : Nat) : Prop :=
  ∀ j, j < 16 * g.N → a + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j

structure Layout (g : LG) (m0 : Memory) : Prop where
  keyLen : g.key.length = 24
  sched : KeySchedOk g.key g.ks
  xLen : g.x.length = 16 * g.N
  bound : 16 * g.N ≤ 2 ^ 36
  hsigned : g.inp.toInt + 16 * g.N ≤ 2 ^ 63
  c0_iv : leBytes 16 g.c0 = g.ivb
  inR : Readable m0 g.inp g.x
  outW : Wr m0 g.out (16 * g.N)
  outR : ∀ j, j < 16 * g.N → (m0.perm (g.out + BitVec.ofNat 64 j)).r = true
  /-- in place or separate buffers -/
  sep : ∀ i j, i < 16 * g.N → j < 16 * g.N →
    g.inp + BitVec.ofNat 64 i = g.out + BitVec.ofNat 64 j → i = j
  keyR : Rd m0 g.keyP 208
  keys : KeysOk g.key (fun j => m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j)))
  keyD : ∀ i, i < 208 → g.Disj g.keyP i
  tabR : RdT m0 g.xiP
  tab : TabOk g.H (fun o => m0.read128 (g.xiP + BitVec.ofNat 64 o))
  tabD : ∀ i, 32 ≤ i → i < 224 → g.Disj g.xiP i
  cR : Rd m0 g.cP 8
  cVal : m0.read64 g.cP = AesGcmGh.c64
  cD : ∀ i, i < 8 → g.Disj g.cP i

/-- Memory after the first `k` output blocks have been written. -/
structure MemAt (g : LG) (m0 m : Memory) (k : Nat) : Prop where
  frame : ∀ a, (∀ j, j < 16 * k → a ≠ g.out + BitVec.ofNat 64 j) → m.cells a = m0.cells a
  mono : Mono m0 m
  perm : ∀ a, m.perm a = m0.perm a
  written : Readable m g.out (g.y.take (16 * k))
  /-- stores only: `isAnon` kept, `lazyFree` never set -/
  wok : WOk m0 m

structure At (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (off k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + off)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  x3 : g.r0 3#5 = g.xiP
  x5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  x8 : g.r0 8#5 = g.keyP
  x10 : g.r0 10#5 = g.cP
  ge8 : 8 ≤ k
  /-- counter blocks of message blocks `k … k+4` -/
  ctr : ∀ j, j < 5 → s.vregs.regs (BitVec.ofNat 5 j) = ctrBlk g.c0 (k + j)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 5)
  v31 : s.vregs.regs 31#5 = oneTop
  /-- output blocks `k-8 … k-1`, not yet hashed -/
  ct : ∀ j, j < 8 → leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (8 + j))) =
    (g.y.drop (16 * (k - 8 + j))).take 16
  /-- GHASH of the first `k-8` output blocks -/
  v19 : s.vregs.regs 19#5 = g.acc (k - 8)
  mem : MemAt g m0 s.mem k

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Loop
/-! # The main loop of the 192-bit encrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The state at `+0xbe0`, the entry of the tail. -/
structure AtTail (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3436)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  /-- GHASH of all `k` output blocks written so far -/
  v19 : s.vregs.regs 19#5 = g.acc k
  /-- `v0`–`v7`: blocks `k … k+7` up to the last `AESE`; the output block is
  `input ^^^ v ^^^ K 10` -/
  keystream : ∀ j, j < 8 → ∀ p : BitVec 128, k + j < g.N →
    leBytes 16 (p ^^^ (s.vregs.regs (BitVec.ofNat 5 j) ^^^
      m0.read128 (g.keyP + BitVec.ofNat 64 192))) =
      gctr g.key (incN (k + j) (blockOfBytes g.ivb)) (leBytes 16 p)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 8)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k
  /-- the segment's entry state, for the registers not listed here (`TailRegs`) -/
  prev : ∃ e, At pl ex g m0 2304 k e ∧ s.vregs = (runI iTail e).vregs

end

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Iface
/-! # Interfaces of the enc-192 proof (q499)

The run of `unroll8_eor3_aes_gcm_enc_128_kernel` on `N ≥ 1` blocks is cut into
* `prologue_run`: `+0x8 … +0x2c` (frame push, `x9 = len`, `x16 = ivec`, `x8 = key`, the
  modulo constant `0xc2 << 56` stored at `sp + 0x40`);
* `front_run`: `+0x2c` to the loop entry `+0x390` (`At 1044 8`), the prepretail `+0x7f8`
  (`At 2304 8`), or, for `N ≤ 8`, the tail `+0xbe0` (`TailIn 0`);
* the main loop (`Loop.lean`, `loop_to_tail`), then `tailIn_of_atTail`;
* `tail_run`: from `TailIn k` (`1 ≤ N - k ≤ 8`) to `AtEnd` at `+0xf24` (the epilogue);
* the epilogue and the contract (`Main.lean`).

`LG.r0` are the general registers at the loop (only `x0`, `x2` change between `+0x390` and
`+0xf24` apart from the scratch registers of the tail); `REnv` says what they hold. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-- The general registers at the loop (`g.r0`), relative to the registers `R` after the prologue. -/
structure REnv (g : LG) (ivP : BitVec 64) (R : BitVec 5 → BitVec 64) : Prop where
  r1 : g.r0 1#5 = BitVec.ofNat 64 (128 * g.N)
  r3 : g.r0 3#5 = g.xiP
  r4 : g.r0 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B)
  r8 : g.r0 8#5 = g.keyP
  r9 : g.r0 9#5 = BitVec.ofNat 64 (16 * g.N)
  r10 : g.r0 10#5 = g.cP
  r16 : g.r0 16#5 = ivP
  /-- `x19 … x30` (and `x31`) as after the prologue -/
  hi : ∀ r : BitVec 5, 19 ≤ r.toNat → g.r0 r = R r

/-- Memory facts beyond `Layout` that the end of the run needs: `Xi` and `ivec` writable, disjoint
from the output and from each other. -/
structure MEnv (g : LG) (m0 : Memory) (ivP : BitVec 64) : Prop where
  N1 : 1 ≤ g.N
  xiW : Wr m0 g.xiP 16
  xiR : Rd m0 g.xiP 16
  ivW : Wr m0 ivP 16
  ivR : Rd m0 ivP 16
  xiD : ∀ i, i < 16 → g.Disj g.xiP i
  ivD : ∀ i, i < 16 → g.Disj ivP i
  xiv : ∀ i j, i < 16 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  /-- the counter register is the `ivec` block -/
  c0 : g.c0 = m0.read128 ivP

/-- The state at `+0xbe0`, the entry of the tail, with `k` blocks done: `AtTail` with the round
key 12 in `v26` in place of the link to the loop. -/
structure TailIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 3436)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xother : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s.regs.regs r = g.r0 r
  /-- GHASH of all `k` output blocks written so far -/
  v19 : s.vregs.regs 19#5 = g.acc k
  /-- `v0`–`v7`: blocks `k … k+7` up to the last `AESE`; the output block is
  `input ^^^ v ^^^ K 10` -/
  keystream : ∀ j, j < 8 → ∀ p : BitVec 128, k + j < g.N →
    leBytes 16 (p ^^^ (s.vregs.regs (BitVec.ofNat 5 j) ^^^
      m0.read128 (g.keyP + BitVec.ofNat 64 192))) =
      gctr g.key (incN (k + j) (blockOfBytes g.ivb)) (leBytes 16 p)
  v26 : s.vregs.regs 26#5 = m0.read128 (g.keyP + BitVec.ofNat 64 192)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 8)
  v31 : s.vregs.regs 31#5 = oneTop
  mem : MemAt g m0 s.mem k

/-- The state at `+0xf24` (the epilogue): everything written, `x0 = |x|`. -/
structure AtEnd (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (ivP : BitVec 64) (R : BitVec 5 → BitVec 64) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 4272)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N)
  hi : ∀ r : BitVec 5, 19 ≤ r.toNat → s.regs.regs r = R r
  /-- only output, `Xi` and `ivec` bytes changed -/
  frame : ∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
    (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ ivP + BitVec.ofNat 64 j) →
    s.mem.cells a = m0.cells a
  perm : ∀ a, s.mem.perm a = m0.perm a
  wok : WOk m0 s.mem
  out : Readable s.mem g.out g.y
  xi : Readable s.mem g.xiP (bytesOfBlock (g.acc g.N))
  iv : Readable s.mem ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb)))

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The state after the prologue (`+0x2c`), from the state `s` at `+0x8`. -/
structure AtPro (pl : Placement) (ex : String → Option (State → State)) (s t : State) : Prop where
  pc : t.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)
  run : t.status = .Running
  code : (P pl ex).CodeLoaded t.mem
  sp : t.sp = s.sp - 80#64
  al : t.spAligned = true
  regs : t.regs.regs = upd (upd (upd (upd s.regs.regs 9#5 (s.regs.regs 1#5 >>> 3)) 16#5
    (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)) 5#5 0xc200000000000000#64
  vregs : t.vregs.regs = s.vregs.regs
  /-- only the 80 bytes below `sp` changed -/
  frame : ∀ a, (∀ j, j < 80 → a ≠ s.sp - 80#64 + BitVec.ofNat 64 j) → t.mem.cells a = s.mem.cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  wok : WOk s.mem t.mem
  /-- the saved `d8 … d15` (`sp - 80 + 8 j`) and the modulo constant at `sp - 80 + 64` -/
  saved : ∀ j, j < 8 → t.mem.read64 (s.sp - 80#64 + BitVec.ofNat 64 (8 * j)) =
    (s.vregs.regs (BitVec.ofNat 5 (8 + j))).truncate 64
  cst : t.mem.read64 (s.sp - 80#64 + 64#64) = AesGcmGh.c64
  zero : t.mem.read64 (s.sp - 80#64 + 72#64) = 0#64

end

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_LoadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iLoad : List Instr :=
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1a#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1a#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1a#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1a#5 0x0c#5 0x0c#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1a#5 0x0d#5 0x0d#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1a#5 0x0f#5 0x0f#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1a#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1a#5 0x0e#5 0x0e#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) ::
  (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_LoadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Load`
(function offsets 0x3a4 to 0x410) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.LoadSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iLoad T.init).getD T.init

end AesGcmKenc192.LoadSeg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_FrontMath
/-! # `Head` (`+0x2c … +0x31c`) and `Load` (`+0x320 … +0x38c`) in mathematical form

`Head`: the first eight counter blocks through eleven AES rounds and the last `AESE` (`v0`–`v7`),
the last round key 12 in `v26`, `Xi` byte-reversed into `v19`, `v30`/`v31` the counter
and its increment, `x4 = inp + len`, `x5` the end of the last full batch, `x10 = sp + 0x40`.
`Load`: the first eight output blocks (`v8`–`v15`, stored at `x2`), the next five counter blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc192

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## Small facts -/

/-! ## `Head` -/

/-! ## `Load` -/

/-- Output block `i` of `Load`: input XOR `v_i` XOR `v26` (`EOR3`). -/
def lct (s : State) (i : Nat) : BitVec 128 :=
  pt s i ^^^ s.vregs.regs (BitVec.ofNat 5 i) ^^^ s.vregs.regs 26#5

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_GlueBack
/-! # The footprint comes back (port of `AesGcmDebianCtKenc/Frame.lean`, `Back.lean`)

`Dlt W m₀ m`: `m` has the permissions and anonymous bits of `m₀`, sets no new lazy-free byte, and
has the same bytes outside `W`. A run that changes only bytes of owned regions leaves a memory
satisfying the same separating conjunction with new contents of those regions (`back1`, `back4`).
Also: distinct pieces of a separating conjunction do not overlap (`disj_*`), and owned bytes that
are `Readable` as `y` hold `y` (`bytes_eq_of_readable`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw

/-- `a` is one of the `n` bytes at `b`. -/
def InR (b : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := ∃ i, i < n ∧ a = b + BitVec.ofNat 64 i

structure Dlt (W : BitVec 64 → Prop) (m0 m : Memory) : Prop where
  perm : ∀ a, m.perm a = m0.perm a
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true
  out : ∀ a, ¬ W a → m.read8 a = m0.read8 a ∧ m.isLazyFree a = m0.isLazyFree a

/-- Copy the `n` bytes at `a` of `src` into `m`. -/
def copy (src m : Memory) (a : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (copy src m a n).write8 (a + BitVec.ofNat 64 n) (src.read8 (a + BitVec.ofNat 64 n))

/-! ## Disjointness of the pieces -/

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_GluePre
/-! # The memory of the contract in a normal form

`Shape`: the four owned regions the kernel writes (output buffer, `Xi`, `ivec`, the 80-byte stack
frame) first, then the separate input (if any), the table, the key schedule and the frame `F`.
`pre_shape` brings `bulkMem ∗ stackFrame ∗ F` into it, `post_of_shape` takes it back to the
postcondition's form. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-- The input when it is a separate buffer. -/
def inPart : Option Bool → BitVec 64 → List (BitVec 8) → SepProp
  | none, _, _ => emp
  | some ro, inp, x => bytesIn ro inp x

def Shape (io : Option Bool) (inp out xiP ivP keyP fr : BitVec 64) (roH roK : Bool)
    (x ks buf xi ivb st : List (BitVec 8)) (H : BitVec 128) (F : SepProp) : SepProp :=
  (out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
    bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_GlueLayout
/-! # `Layout`, `MEnv` and the tail's three extra facts from a memory in `Shape` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-- The facts the run needs of the memory `m0` after the prologue. -/
structure GFacts (g : LG) (m0 : Memory) (ivP fr : BitVec 64) : Prop where
  L : Layout g m0
  M : MEnv g m0 ivP
  hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j
  houtR : Rd m0 g.out (16 * g.N)
  xi : Readable m0 g.xiP g.xi
  frO : ∀ i j, i < 80 → j < 16 * g.N → fr + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j
  frX : ∀ i j, i < 80 → j < 16 → fr + BitVec.ofNat 64 i ≠ g.xiP + BitVec.ofNat 64 j
  frI : ∀ i j, i < 80 → j < 16 → fr + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_ProMem
/-! # Memory facts for the prologue: pairs of 64-bit stores below `sp` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-- Two 64-bit stores at `b + o` and `b + o + 8` (one `stp`). -/
def pro_pw (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) : Memory :=
  (m.write64 (b + BitVec.ofNat 64 o) x).write64 (b + BitVec.ofNat 64 (o + 8)) y

/-- The memory after the prologue's five `stp`s (`b = sp - 0x50`). -/
def proMem (m : Memory) (b : BitVec 64) (v : BitVec 5 → BitVec 128) : Memory :=
  pro_pw (pro_pw (pro_pw (pro_pw m b 0 ((v 8#5).truncate 64) ((v 9#5).truncate 64)) b 16 ((v 10#5).truncate 64)
    ((v 11#5).truncate 64)) b 32 ((v 12#5).truncate 64) ((v 13#5).truncate 64)) b 48
    ((v 14#5).truncate 64) ((v 15#5).truncate 64)

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Pro
/-! # The prologue `+0x8 … +0x2c`: one lemma per instruction over an opaque state

Port of the constant-time batch's `chainPro` (`AesGcmDebianCtKenc/Top.lean`), tracking the memory
(`proMem`) and the vector registers instead of permissions only. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-- The registers after the prologue. -/
def proR (r : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd r 9#5 (r 1#5 >>> 3)) 16#5 (r 4#5)) 8#5 (r 5#5)) 5#5 0xc200000000000000#64

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iStage1 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) ::
  (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x09#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage1`
(function offsets 0xe5c to 0xe8c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Stage1Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iStage1 T.init).getD T.init

end AesGcmKenc192.Stage1Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iStage2 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage2`
(function offsets 0xe8c to 0xec4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Stage2Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iStage2 T.init).getD T.init

end AesGcmKenc192.Stage2Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iStage3 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage3`
(function offsets 0xec4 to 0xf00) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Stage3Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iStage3 T.init).getD T.init

end AesGcmKenc192.Stage3Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iStage4 : List Instr :=
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x09#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage4`
(function offsets 0xf00 to 0xf38) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Stage4Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iStage4 T.init).getD T.init

end AesGcmKenc192.Stage4Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKenc192
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def iStage5 : List Instr :=
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x09#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) ::
  (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5) ::
  (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5) ::
  (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5) ::
  (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_Stage5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage5`
(function offsets 0xf38 to 0xf80) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192.Stage5Seg
open Arm64 Arm64.Obj AesGcmFw AesGcmKenc192 AesGcmKenc192.T

def sym : T.SSt := (T.run iStage5 T.init).getD T.init

end AesGcmKenc192.Stage5Seg
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TlMath
/-! # Math for the tail `+0xbe0 … +0xf24` of the 192-bit encrypt kernel

Lane lemmas for the Karatsuba products of the tail stages, the counter decrement `sub4s`, the
partial GHASH sums over the tail blocks (`sL`, `sH`, `sM`) and their reduction, GHASH over `r`
output blocks, and memory facts for single 128-bit stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

/-! ## The counter decrement of the cascade -/

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

def sL (H : BitVec 128) (r : Nat) (c : Nat → BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | q + 1 => sL H r c q ^^^ pm (lo (c q)) (lo (twist (hpow H (r - q))))
def sH (H : BitVec 128) (r : Nat) (c : Nat → BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | q + 1 => sH H r c q ^^^ pm (hi (c q)) (hi (twist (hpow H (r - q))))
def sM (H : BitVec 128) (r : Nat) (c : Nat → BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | q + 1 => sM H r c q ^^^ pm (lo (c q) ^^^ hi (c q))
      (lo (twist (hpow H (r - q))) ^^^ hi (twist (hpow H (r - q))))

/-- The tail blocks: block `0` absorbs the tag `Y`. -/
def tblk (Y : BitVec 128) (b : Nat → BitVec 128) (i : Nat) : BitVec 128 :=
  (if i = 0 then Y else 0) ^^^ b i

/-! ## Memory -/

end AesGcmKenc192
end

section
-- module Solutions.AesGcmKencC192.Kenc192_TlInv
/-! # Invariants of the tail

With `k` blocks done on entry and `r = N - k` tail blocks:
* `CC k c s` — after `TStart` and `Casc1 … Casc(c-1)` (`1 ≤ c ≤ 8`), so `r ≤ 9 - c`: the first tail
  block is computed (`v9`), the counter registers are shifted down by `c - 1`, `v30` counts back.
* `SI k q i s` — at the entry of `Stage i` (`i ≤ 7`) or of `Fin` (`i = 8`), `q = i + r - 9` tail
  blocks stored and hashed into the Karatsuba sums `v17`/`v18`/`v19`, block `k + q` pending in `v9`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKenc192

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-- Round key 10. -/
def K12 (g : LG) (m0 : Memory) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 192)
/-- The table entry at `Xi + o`. -/
def Tm (g : LG) (m0 : Memory) (o : Nat) : BitVec 128 := m0.read128 (g.xiP + BitVec.ofNat 64 o)
/-- The bytes of output block `j`. -/
def yb (g : LG) (j : Nat) : List (BitVec 8) := (g.y.drop (16 * j)).take 16
/-- The tail blocks after `k` as GHASH inputs, the first absorbing the tag. -/
def tb (g : LG) (k : Nat) : Nat → BitVec 128 :=
  tblk (g.acc k) (fun i => blockOfBytes (yb g (k + i)))

/-- `v` is the keystream register of message block `j` (before the final `EOR3`). -/
def KS (g : LG) (m0 : Memory) (v : BitVec 128) (j : Nat) : Prop :=
  ∀ p : BitVec 128, j < g.N →
    leBytes 16 (p ^^^ (v ^^^ K12 g m0)) = gctr g.key (incN j (blockOfBytes g.ivb)) (leBytes 16 p)

/-- The table registers loaded by `TStart`. -/
structure HA (g : LG) (m0 : Memory) (s : State) : Prop where
  v20 : s.vregs.regs 20#5 = ext8 (Tm g m0 128) (Tm g m0 128)
  v21 : s.vregs.regs 21#5 = Tm g m0 144
  v22 : s.vregs.regs 22#5 = ext8 (Tm g m0 160) (Tm g m0 160)
  v23 : s.vregs.regs 23#5 = ext8 (Tm g m0 176) (Tm g m0 176)
  v24 : s.vregs.regs 24#5 = Tm g m0 192
  v25 : s.vregs.regs 25#5 = ext8 (Tm g m0 208) (Tm g m0 208)

/-- Entry of `Stage i` (`i = 8`: `Fin`). -/
def stPc : Nat → Nat
  | 1 => 43404
  | 2 => 43452
  | 3 => 43508
  | 4 => 43568
  | 5 => 43624
  | 6 => 43696
  | 7 => 43760
  | _ => 43832

/-- Common facts of the tail states. -/
structure TB (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (s : State) : Prop where
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  xo : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → s.regs.regs r = g.r0 r
  v29 : s.vregs.regs 29#5 = K12 g m0

/-- At the entry of `Stage i` / `Fin`, `q` tail blocks done. -/
structure SI (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k q i : Nat) (s : State) : Prop where
  B : TB pl ex g m0 s
  pc : s.pc = pl.base + BitVec.ofNat 64 (stPc i)
  hq : q + 9 = i + (g.N - k)
  hi : 1 ≤ i ∧ i ≤ 8
  hk : k < g.N
  hr : g.N ≤ k + 8
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + q + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (k + q))
  v9 : leBytes 16 (s.vregs.regs 9#5) = yb g (k + q)
  v16 : s.vregs.regs 16#5 = if q = 0 then ext8 (g.acc k) (g.acc k) else 0
  acc : 2 ≤ i → s.vregs.regs 17#5 = sL g.H (g.N - k) (tb g k) q ∧
    s.vregs.regs 18#5 = sM g.H (g.N - k) (tb g k) q ∧
    s.vregs.regs 19#5 = sH g.H (g.N - k) (tb g k) q
  ks : ∀ j, i ≤ j → j ≤ 7 → KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + q + 1 + (j - i))
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 g.N
  hA : i ≤ 4 → HA g m0 s
  hB : i = 6 → s.vregs.regs 24#5 = Tm g m0 96
  hC : i = 8 → s.vregs.regs 21#5 = Tm g m0 48
  mem : MemAt g m0 s.mem (k + q)

/-- After `TStart` and `Casc1 … Casc(c-1)`. -/
structure CC (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k c : Nat) (s : State) : Prop where
  B : TB pl ex g m0 s
  hc : 1 ≤ c ∧ c ≤ 8
  hk : k < g.N
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  x5 : s.regs.regs 5#5 = BitVec.ofNat 64 (16 * (g.N - k))
  v9 : leBytes 16 (s.vregs.regs 9#5) = yb g k
  v16 : s.vregs.regs 16#5 = ext8 (g.acc k) (g.acc k)
  acc : 2 ≤ c → s.vregs.regs 17#5 = 0 ∧ s.vregs.regs 18#5 = 0 ∧ s.vregs.regs 19#5 = 0
  ks : ∀ j, c ≤ j → j ≤ 7 → KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + 1 + (j - c))
  ks1 : KS g m0 (s.vregs.regs 1#5) (k + 1)
  v30 : s.vregs.regs 30#5 = rawCtr g.c0 (k + 9 - c)
  v31 : s.vregs.regs 31#5 = oneTop
  hA : c ≤ 5 → HA g m0 s
  hB : 6 ≤ c → s.vregs.regs 24#5 = Tm g m0 96
  hC : c = 8 → s.vregs.regs 21#5 = Tm g m0 48
  mem : MemAt g m0 s.mem k

end AesGcmKenc192
end


