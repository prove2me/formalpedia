-- Prove2me | solution 1 for AesGcmKdw.stage_core
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T18:58:07.398513+00:00
-- url     : https://prove2.me/submissions/82b3493e-7658-4548-a50e-2cfcea5eec1b

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_2c.hex_60.Thm_AesGcmFw_add_add_ofNat
import Theorems.hex_6b.hex_b7.Thm_AesGcmKdw_memAt_write
import Theorems.hex_8a.hex_52.Thm_AesGcmKdw_out_of_ks

section
-- module Solutions.AesGcmDebianKdec.Fw.Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Base.Ctr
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

/-- The block (SP 800-38D) held by the 16 bytes of the register value `v` is `v` with its bytes
reversed. -/
theorem blockOfBytes_leBytes (v : BitVec 128) :
    blockOfBytes (leBytes 16 v) =
      v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8 ++
      v.extractLsb' 64 8 ++ v.extractLsb' 72 8 ++ v.extractLsb' 80 8 ++ v.extractLsb' 88 8 ++
      v.extractLsb' 96 8 ++ v.extractLsb' 104 8 ++ v.extractLsb' 112 8 ++ v.extractLsb' 120 8 := by
  have h : leBytes 16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8, v.extractLsb' 64 8, v.extractLsb' 72 8, v.extractLsb' 80 8,
      v.extractLsb' 88 8, v.extractLsb' 96 8, v.extractLsb' 104 8, v.extractLsb' 112 8,
      v.extractLsb' 120 8] := rfl
  rw [h]
  generalize v.extractLsb' 0 8 = a0, v.extractLsb' 8 8 = a1, v.extractLsb' 16 8 = a2,
    v.extractLsb' 24 8 = a3, v.extractLsb' 32 8 = a4, v.extractLsb' 40 8 = a5,
    v.extractLsb' 48 8 = a6, v.extractLsb' 56 8 = a7, v.extractLsb' 64 8 = a8,
    v.extractLsb' 72 8 = a9, v.extractLsb' 80 8 = a10, v.extractLsb' 88 8 = a11,
    v.extractLsb' 96 8 = a12, v.extractLsb' 104 8 = a13, v.extractLsb' 112 8 = a14,
    v.extractLsb' 120 8 = a15
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianKdec.BodyMath
/-! # The main loop body of the 128-bit decrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's input ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 AesGcmFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## GHASH -/

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes10` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

theorem revD_eq (d : BitVec 64) : AesGcmFw.revD d = byteRev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmFw.revD, List.range', -BitVec.getLsbD_eq_getElem]
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-- The register `swap64 (rev64 v)` is the GCM block of the bytes of `v`. -/
theorem swap_rev64 (v : BitVec 128) :
    swap64 (AesGcmFw.rev64 v) = blockOfBytes (leBytes 16 v) := by
  rw [AesGcmKdec.blockOfBytes_leBytes]
  unfold swap64 AesGcmFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-! ## The counter -/

/-! ## The cipher -/

/-! ## The table -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.TRunDefs
/-! # The tail of the dec-128 kernel (`+0xbe0 … +0xf28`): definitions and generic lemmas

`KS g m0 v b`: register `v` is the keystream of block `b` up to the last `EOR` with round key 10.
The GHASH of the tail: the blocks `k … N-1` (the first absorbing `acc k`) are multiplied by
`H^r … H^1`; `aL/aH/aM H n cs` are the three accumulators of a prefix `cs` of the entries when `n`
blocks remain after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

theorem ents_succ (g : LG) (k n : Nat) : ents g k (n + 1) = ents g k n ++ [ent g k n] := by
  simp only [ents, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem ents_zero (g : LG) (k : Nat) : ents g k 0 = [] := rfl

theorem aL_snoc (H : BitVec 128) (c : BitVec 128) :
    ∀ (n : Nat) (cs : List (BitVec 128)),
      aL H n (cs ++ [c]) = aL H (n + 1) cs ^^^ pm (lo c) (lo (pw H (n + 1)))
  | n, [] => by simp [aL]
  | n, d :: cs => by
    simp only [List.cons_append, aL, List.length_append, List.length_cons, List.length_nil]
    rw [aL_snoc H c n cs, show n + (cs.length + (0 + 1)) + 1 = n + 1 + cs.length + 1 by omega,
      BitVec.xor_assoc]

theorem aH_snoc (H : BitVec 128) (c : BitVec 128) :
    ∀ (n : Nat) (cs : List (BitVec 128)),
      aH H n (cs ++ [c]) = aH H (n + 1) cs ^^^ pm (hi c) (hi (pw H (n + 1)))
  | n, [] => by simp [aH]
  | n, d :: cs => by
    simp only [List.cons_append, aH, List.length_append, List.length_cons, List.length_nil]
    rw [aH_snoc H c n cs, show n + (cs.length + (0 + 1)) + 1 = n + 1 + cs.length + 1 by omega,
      BitVec.xor_assoc]

theorem aM_snoc (H : BitVec 128) (c : BitVec 128) :
    ∀ (n : Nat) (cs : List (BitVec 128)),
      aM H n (cs ++ [c]) = aM H (n + 1) cs ^^^
        pm (lo c ^^^ hi c) (lo (pw H (n + 1)) ^^^ hi (pw H (n + 1)))
  | n, [] => by simp [aM]
  | n, d :: cs => by
    simp only [List.cons_append, aM, List.length_append, List.length_cons, List.length_nil]
    rw [aM_snoc H c n cs, show n + (cs.length + (0 + 1)) + 1 = n + 1 + cs.length + 1 by omega,
      BitVec.xor_assoc]

/-! ## GHASH over `r` blocks -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.TRunLem
/-! # The tail of the dec-128 kernel: lane algebra and memory lemmas -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

theorem swap_swap (v : BitVec 128) : swap64 (swap64 v) = v := by
  unfold swap64; rw [lo_append, hi_append, hi_lo_self]
theorem swap_xor (a b : BitVec 128) : swap64 (a ^^^ b) = swap64 a ^^^ swap64 b := by
  unfold swap64; rw [lo_x, hi_x, app_x]
theorem swap_zero : swap64 0 = 0 := by decide

/-! ## Memory -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.TRunInv
/-! # The tail of the dec-128 kernel: invariants at the cascade and at the stages

`CIn k c s`: at the cascade segment `Casc c` (`c = 1 … 7`), `r = N - k ≤ 8 - c` blocks left,
the first block's input and output in `v9`/`v12`, `c - 1` keystream shifts done.
`SIn k i b s`: at stage `i` (`i = 1 … 7`; `8` is `Fin` at `+0xe7c`), block `b = N - 9 + i` loaded
in `v9` with its output in `v12` (not stored), the blocks `k … b-1` hashed into `v17`/`v19`/`v18`
with the powers `H^(N-k) … H^(N-b+1)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The current block of a stage as an entry of the tail's GHASH. -/
theorem stage_ent {k b : Nat} (hkb : k ≤ b) {v9 v16 : BitVec 128}
    (h9 : leBytes 16 v9 = inB g b) (h16 : v16 = if b = k then swap64 (g.acc k) else 0) :
    swap64 (AesGcmFw.rev64 v9 ^^^ v16) = ent g k (b - k) := by
  rw [swap_xor, swap_rev64, h9, h16]
  unfold ent
  by_cases h : b = k
  · subst h
    simp only [if_true, Nat.sub_self, swap_swap, xb]
    rw [BitVec.xor_comm]
  · rw [if_neg h, if_neg (by omega), swap_zero, xb, Nat.add_sub_cancel' hkb]
    exact BitVec.xor_zero

/-- **The common step of the stages.** -/
theorem stage_core_oai (L : Layout g m0) {k i b : Nat} (hi1 : 1 ≤ i) (hi7 : i ≤ 7) {s s' : State}
    (I : SIn pl ex g m0 k i b s)
    (hrun : s'.status = .Running) (hCL : (P pl ex).CodeLoaded s'.mem)
    (hpc : s'.pc = pl.base + BitVec.ofNat 64 (stOff (i + 1))) (hal : s'.spAligned = true)
    (hsp : s'.sp = s.sp)
    (hx0 : s'.regs.regs 0#5 = s.regs.regs 0#5 + 0x10#64)
    (hx2 : s'.regs.regs 2#5 = s.regs.regs 2#5 + 16#64)
    (hxo : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → s'.regs.regs r = s.regs.regs r)
    (hm : s'.mem = s.mem.write128 (s.regs.regs 2#5) (s.vregs.regs 12#5))
    (h9 : leBytes 16 (s'.vregs.regs 9#5) = inB g (b + 1))
    (h12 : s'.vregs.regs 12#5 =
      s'.vregs.regs 9#5 ^^^ s.vregs.regs (BitVec.ofNat 5 i) ^^^ s.vregs.regs 29#5)
    (h16 : s'.vregs.regs 16#5 = 0)
    (h17 : s'.vregs.regs 17#5 = (if i = 1 then 0 else s.vregs.regs 17#5) ^^^
      pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (pw g.H (9 - i))))
    (h19 : s'.vregs.regs 19#5 = (if i = 1 then 0 else s.vregs.regs 19#5) ^^^
      pm (hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (hi (pw g.H (9 - i))))
    (h18 : s'.vregs.regs 18#5 = (if i = 1 then 0 else s.vregs.regs 18#5) ^^^
      pm (lo (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)) ^^^
          hi (swap64 (AesGcmFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5)))
        (lo (pw g.H (9 - i)) ^^^ hi (pw g.H (9 - i))))
    (h29 : s'.vregs.regs 29#5 = s.vregs.regs 29#5)
    (h30 : s'.vregs.regs 30#5 = s.vregs.regs 30#5)
    (h31 : s'.vregs.regs 31#5 = s.vregs.regs 31#5)
    (hks : ∀ j, i + 1 ≤ j → j < 8 →
      s'.vregs.regs (BitVec.ofNat 5 j) = s.vregs.regs (BitVec.ofNat 5 j))
    (htab : TabR g.H (i + 1) s') :
    SIn pl ex g m0 k (i + 1) (b + 1) s' := by
  have hbN : b < g.N := by have := I.hb; omega
  have he := stage_ent I.hkb I.v9 I.v16
  rw [he] at h17 h19 h18
  have hsn : ents g k (b + 1 - k) = ents g k (b - k) ++ [ent g k (b - k)] := by
    rw [show b + 1 - k = (b - k) + 1 by have := I.hkb; omega, ents_succ]
  have e9 : 9 - (i + 1) + 1 = 9 - i := by omega
  have old : ∀ (f : Nat → List (BitVec 128) → BitVec 128) (v : BitVec 128),
      (2 ≤ i → v = f (9 - i) (ents g k (b - k))) → f (9 - i) [] = 0 →
      (if i = 1 then 0 else v) = f (9 - i) (ents g k (b - k)) := by
    intro f v hv h0
    by_cases h : i = 1
    · subst h
      have : b = k := by have := I.hb; have := I.hk8; have := I.hkb; omega
      rw [if_pos rfl, this, Nat.sub_self, ents_zero, h0]
    · rw [if_neg h]; exact hv (by omega)
  refine
    { pc := hpc, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
      hb := by have := I.hb; omega
      hkb := by have := I.hkb; omega
      hk8 := I.hk8
      x0 := by
        rw [hx0, I.x0, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
        congr 2
      x2 := by
        rw [hx2, I.x2, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
        congr 2
      xother := fun r h0 h2 h5 => by rw [hxo r h0 h2]; exact I.xother r h0 h2 h5
      v9 := h9
      v12 := by
        rw [h12, I.v29]
        exact out_of_ks L (by
          have := I.ks i (Nat.le_refl _) (by omega)
          rwa [Nat.sub_self, Nat.add_zero] at this) (by have := I.hb; omega) h9
      v16 := by rw [h16, if_neg (by have := I.hkb; omega)]
      v29 := by rw [h29]; exact I.v29
      ks := fun j hj1 hj2 => by
        rw [hks j hj1 hj2]
        have := I.ks j (by omega) hj2
        rwa [show b + 1 + (j - i) = b + 1 + 1 + (j - (i + 1)) by omega] at this
      a17 := fun _ => by
        rw [h17, old (aL g.H) _ I.a17 rfl, hsn, aL_snoc, e9]
      a19 := fun _ => by
        rw [h19, old (aH g.H) _ I.a19 rfl, hsn, aH_snoc, e9]
      a18 := fun _ => by
        rw [h18, old (aM g.H) _ I.a18 rfl, hsn, aM_snoc, e9]
      tab := htab
      v30 := by rw [h30]; exact I.v30
      v31 := by rw [h31]; exact I.v31
      mem := by
        rw [hm, I.x2]
        exact memAt_write L I.mem hbN _ I.v12 }

end

end AesGcmKdw
end

theorem solution : type_of% @AesGcmKdw.stage_core_oai := @AesGcmKdw.stage_core_oai
