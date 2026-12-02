-- Prove2me | solution 1 for AesGcmPlain.end_mem_pf
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:13:08.175156+00:00
-- url     : https://prove2.me/submissions/ea289b12-a06d-47c2-ae3c-2d08828b01c2

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_1f.hex_f5.Def_PlnF000
import Theorems.hex_20.hex_54.Thm_AesGcmPlain_memAt_wb_pf

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Pieces
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

end Arm64
end

section
-- module Solutions.AesGcmDebianAllPlainE.Kdec.Base.Ctr
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

theorem chunks16_length (x : List (BitVec 8)) (n : Nat) (hx : x.length = 16 * n) :
    (chunks16 x).length = n := by
  simp [chunks16, hx]; omega

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

/-! ## Counter mode, block by block -/

theorem incN_zero (c : BitVec 128) : incN 0 c = c := by rw [incN]

theorem incN_succ' (k : Nat) (c : BitVec 128) : incN (k + 1) c = inc32 (incN k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (inc32 c)

theorem gctr_fold (E : BitVec 128 → List (BitVec 8)) (c : BitVec 128) (L : List (List (BitVec 8))) :
    ∀ (k : Nat) (acc : List (BitVec 8)),
    (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
      (acc.1 ++ xorBytes Xi (E acc.2), inc32 acc.2)) (acc, incN k c)).1 =
    acc ++ ((L.zipIdx k).flatMap fun p => xorBytes p.1 (E (incN p.2 c))) := by
  induction L with
  | nil => intro k acc; simp
  | cons a L ih =>
    intro k acc
    simp only [List.foldl_cons, ← incN_succ', List.zipIdx_cons, List.flatMap_cons]
    rw [ih (k + 1), List.append_assoc]

/-- `GCTR` block by block. -/
theorem gctr_eq_flatMap (key x : List (BitVec 8)) (icb : BitVec 128) :
    gctr key icb x =
      (chunks16 x).zipIdx.flatMap fun p => xorBytes p.1 (encrypt key (bytesOfBlock (incN p.2 icb))) := by
  have h := gctr_fold (fun b => encrypt key (bytesOfBlock b)) icb (chunks16 x) 0 []
  rw [incN_zero, List.nil_append] at h
  exact h

theorem incN_add (a b : Nat) (c : BitVec 128) : incN (a + b) c = incN b (incN a c) := by
  induction a generalizing c with
  | zero => simp [incN]
  | succ a ih => rw [Nat.succ_add]; exact ih (inc32 c)

theorem ctrFlat_append (E : BitVec 128 → List (BitVec 8)) (icb : BitVec 128)
    (A B : List (List (BitVec 8))) :
    ((A ++ B).zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) =
      (A.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) ++
      (B.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 (incN A.length icb)))) := by
  rw [List.zipIdx_append, List.flatMap_append, Nat.zero_add]
  congr 1
  rw [List.zipIdx_eq_map_add (l := B) (i := A.length), List.flatMap_map]
  congr 1
  funext p
  simp only [Prod.map, id_eq, incN_add]

/-- `GCTR` splits at a block boundary, the second part starting at the advanced counter. -/
theorem gctr_append (key a b : List (BitVec 8)) (icb : BitVec 128) (n : Nat) (ha : a.length = 16 * n) :
    gctr key icb (a ++ b) = gctr key icb a ++ gctr key (incN n icb) b := by
  have h := ctrFlat_append (fun c => encrypt key (bytesOfBlock c)) icb (chunks16 a) (chunks16 b)
  rw [chunks16_length a n ha, ← chunks16_append a b n ha] at h
  exact (gctr_eq_flatMap key (a ++ b) icb).trans (h.trans (by
    exact congrArg₂ (· ++ ·) (gctr_eq_flatMap key a icb).symm
      (gctr_eq_flatMap key b (incN n icb)).symm))

theorem gctr_block (key x : List (BitVec 8)) (icb : BitVec 128) (hx : x.length = 16) :
    gctr key icb x = xorBytes x (encrypt key (bytesOfBlock icb)) := by
  have h : chunks16 x = [x] := by
    unfold chunks16
    rw [show (x.length + 15) / 16 = 1 by omega]
    simp [List.take_of_length_le (Nat.le_of_eq hx)]
  rw [gctr_eq_flatMap, h]
  simp [incN]

/-! ## The code's counter -/

theorem ex_hi (a : BitVec 32) (b c d : BitVec 32) :
    (a ++ b ++ c ++ d).extractLsb' 96 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ¬ 96 + i < 32 := by omega
  have h2 : ¬ 96 + i - 32 < 32 := by omega
  have h3 : ¬ 96 + i - 32 - 32 < 32 := by omega
  have e : 96 + i - 32 - 32 - 32 = i := by omega
  rw [BitVec.getLsbD_extractLsb']
  simp only [BitVec.getLsbD_append, h1, h2, h3, ↓reduceIte, e, hi, decide_true, Bool.true_and]

theorem rev32q_addTop_rev32q (i : BitVec 32) (v : BitVec 128) :
    rev32q (addTop i (rev32q v)) =
      bswap32 (bswap32 (v.extractLsb' 96 32) + i) ++ v.extractLsb' 0 96 := by
  have h1 : (rev32q v).extractLsb' 96 32 = bswap32 (v.extractLsb' 96 32) := ex_hi _ _ _ _
  have h2 : (rev32q v).extractLsb' 0 96 =
      bswap32 (v.extractLsb' 64 32) ++ bswap32 (v.extractLsb' 32 32) ++ bswap32 (v.extractLsb' 0 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [rev32q, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    interval_cases j <;> simp
  unfold addTop
  rw [h1, h2]
  generalize bswap32 (v.extractLsb' 96 32) + i = t
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rev32q, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem inc32_eq (X : BitVec 128) :
    inc32 X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32) := by
  have e : (X + 1#128).extractLsb' 0 32 = X.extractLsb' 0 32 + 1#32 := by
    rw [← BitVec.setWidth_eq_extractLsb' (by omega), ← BitVec.setWidth_eq_extractLsb' (by omega),
      BitVec.setWidth_add _ _ (by omega)]
    rfl
  rw [← e]
  unfold inc32
  rw [show (X + 1 : BitVec 128) = X + 1#128 from rfl]
  generalize X + 1#128 = Y
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  interval_cases i <;> simp

theorem incN_eq (n : Nat) (X : BitVec 128) :
    incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n) := by
  induction n generalizing X with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    show X.getLsbD i = (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 0#32)).getLsbD i
    rw [BitVec.add_zero, BitVec.getLsbD_append]
    by_cases h : i < 32
    · simp [h]
    · simp only [h, BitVec.getLsbD_extractLsb', decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show 32 + (i - 32) = i by omega, decide_eq_true (by omega : i - 32 < 96), Bool.true_and]
  | succ n ih =>
    show incN n (inc32 X) = _
    rw [ih, inc32_eq]
    have h1 : (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32)).extractLsb' 32 96 =
        X.extractLsb' 32 96 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : ¬ 32 + i < 32 := by omega
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, if_neg (by simpa using this),
        show 32 + i - 32 = i by omega, BitVec.getLsbD_extractLsb']
      simp [hi]
    have h2 : (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32)).extractLsb' 0 32 =
        X.extractLsb' 0 32 + 1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append, if_pos (by simpa using hi)]
      simp [hi]
    rw [h1, h2, BitVec.add_assoc]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [Nat.add_comm]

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

/-- **The code's counter.** Byte-reversing the lanes of the counter block `v`, adding `i` to the top
lane and byte-reversing again gives the bytes of `inc_32` applied `i` times. -/
theorem ctr_bytes (i : Nat) (v : BitVec 128) :
    leBytes 16 (rev32q (addTop (BitVec.ofNat 32 i) (rev32q v))) =
      bytesOfBlock (incN i (blockOfBytes (leBytes 16 v))) := by
  rw [rev32q_addTop_rev32q, incN_eq]
  have h1 : (blockOfBytes (leBytes 16 v)).extractLsb' 0 32 = bswap32 (v.extractLsb' 96 32) := by
    rw [blockOfBytes_leBytes]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [bswap32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    interval_cases j <;> simp
  have h2 : bytesOfBlock ((blockOfBytes (leBytes 16 v)).extractLsb' 32 96 ++
        (bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i)) =
      leBytes 16 (bswap32 (bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i) ++
        v.extractLsb' 0 96) := by
    rw [blockOfBytes_leBytes]
    generalize bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i = t
    unfold bytesOfBlock leBytes
    apply List.map_congr_left
    intro k hk
    have hk : k < 16 := List.mem_range.mp hk
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [bswap32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    interval_cases k <;> interval_cases j <;> simp
  rw [h1, h2]

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainE.Kdec.Base.Aes
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Fips197


/-! ## On byte lists -/


/-! ## The cipher -/

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

theorem encrypt_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (p : List (BitVec 8)) :
    (encrypt key p).length = 16 := by
  obtain ⟨hk, hl, ht, _⟩ := h
  have hr : rounds key.length ≤ 14 := by rcases hk with h | h | h <;> simp [rounds, h]
  have he : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    rw [← ht, List.length_take, hl]; omega
  unfold encrypt cipher
  simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, he]
  have : ∀ l : List (BitVec 8), (shiftRows l).length = 16 := fun l => by simp [shiftRows]
  rw [this]; omega

theorem gctr_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (x : List (BitVec 8)) :
    ∀ (n : Nat) (c : BitVec 128), x.length = 16 * n → (Sp80038D.gctr key c x).length = x.length := by
  intro n
  induction n generalizing x with
  | zero =>
    intro c hx
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ n ih =>
    intro c hx
    have h1 : (x.take 16).length = 16 := by rw [List.length_take]; omega
    have h2 : (x.drop 16).length = 16 * n := by rw [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop 16 x]
    rw [gctr_append key (x.take 16) (x.drop 16) c 1 (by omega), List.length_append,
      gctr_block key (x.take 16) c h1, ih (x.drop 16) _ h2, xorBytes, List.length_zipWith,
      encrypt_length h, h1, h2]
    omega

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainE.Fw.Mem
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainE.PEnds
/-! # The ends of the plain kernels: entry branch, prologue, epilogue

All six `aes_gcm_{enc,dec}_*_kernel` functions share
* `+0x0 bti c; +0x4 cbz x1, …` (`reach_entry`);
* the prologue `+0x8 … +0x28` (nine words, `prologue_run`): `stp x19, x20, [sp, #-0x70]!`,
  `mov x16, x4`, `mov x8, x5`, `stp x21, x22 / x23, x24` at `sp + 0x10 / 0x20`, and
  `stp d8 … d15` at `sp + 0x30 … 0x60`;
* the epilogue (eight words, `reach_epilogue`): `ldp x21, x22 / x23, x24`, `ldp d8 … d15`,
  `ldp x19, x20, [sp], #0x70`, `ret`.

The frame is the 112 bytes below the entry `sp`; byte `8 j` of it holds saved register `j`
(`savedVal`: `x19 … x24`, then the low halves of `v8 … v15`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-! ## Stores keep the anonymous bit and never set `lazyFree` -/

theorem WOk.trans {a b c : Memory} (h : WOk a b) (k : WOk b c) : WOk a c :=
  ⟨fun x => (k.anon x).trans (h.anon x), fun x y => h.lazy x (k.lazy x y)⟩

theorem wok_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : WOk m (m.write8 x v) := by
  refine ⟨fun a => Memory.isAnon_write8' m x a v, fun a h => ?_⟩
  by_cases e : a = x
  · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
  · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h

theorem wok_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : WOk m (m.write64 x v) := by
  unfold Memory.write64
  dsimp only
  exact ((((((((wok_write8 _ _ _).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _))

theorem wok_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : WOk m (m.write128 x v) := by
  unfold Memory.write128
  dsimp only
  exact (wok_write64 _ _ _).trans (wok_write64 _ _ _)

/-! ## Bytes -/

theorem off_ne (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    a + BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 y := by
  intro e
  have := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]


/-! ## Entry -/

/-! ## Prologue -/

/-! ## Epilogue -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.PBase
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-! ## Stores -/

theorem w128_cells (m : Memory) (a b : BitVec 64) (v : BitVec 128)
    (h : ∀ j, j < 16 → b ≠ a + BitVec.ofNat 64 j) : (m.write128 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  have h8 : b ≠ a + 8#64 := h 8 (by omega)
  have h9 : b ≠ a + 9#64 := h 9 (by omega)
  have h10 : b ≠ a + 10#64 := h 10 (by omega)
  have h11 : b ≠ a + 11#64 := h 11 (by omega)
  have h12 : b ≠ a + 12#64 := h 12 (by omega)
  have h13 : b ≠ a + 13#64 := h 13 (by omega)
  have h14 : b ≠ a + 14#64 := h 14 (by omega)
  have h15 : b ≠ a + 15#64 := h 15 (by omega)
  simp only [Memory.write128, Memory.write64, Memory.write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

theorem w128_perm (m : Memory) (a b : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm b = m.perm b := by
  simp only [Memory.write128, Memory.write64, Memory.perm_write8']

theorem w128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 ∧
    (m.write128 a v).isLazyFree (a + BitVec.ofNat 64 j) = false := by
  constructor <;>
  · interval_cases j <;>
    simp (disch := (rw [Ne, BitVec.add_right_inj]; decide)) only [Memory.write128, Memory.write64,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Memory.read8_write8_ne',
      Memory.read8_write8_same', Memory.isLazyFree_write8_ne', Memory.isLazyFree_write8_same'] <;>
    (try (apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi', -BitVec.getLsbD_eq_getElem,
      show i < 64 by omega, show 8 + i < 64 by omega, show 16 + i < 64 by omega,
      show 24 + i < 64 by omega, show 32 + i < 64 by omega, show 40 + i < 64 by omega,
      show 48 + i < 64 by omega, show 56 + i < 64 by omega, ← Nat.add_assoc]))

theorem lazy_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.isLazyFree a = m.isLazyFree a := by simp only [Memory.isLazyFree, h]

/-! ## Reads -/

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.PMath
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Mathematics of the plain (`aes-gcm-armv8_64`) kernels, independent of the machine code

The plain kernels build each counter block in general registers: `x10` holds bytes 0–7 of `ivec`,
the low word of `x11` bytes 8–11, and `w12` the byte-reversed 32-bit counter, so the block is
`fmov d, x10; fmov v.d[1], x9` with `x9 = (rev w12) << 32 | w11` (`ctrW`).  The output halves are
XORed with the last round key held in `x13`/`x14` and stored with `stp`.  At the end
`str w9, [x16, #12]` writes the next counter word back to `ivec`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

theorem ctrW_eq (c0 : BitVec 128) (j : Nat) :
    ctrW c0 j = AesGcmKdec.rev32q (AesGcmKdec.addTop (BitVec.ofNat 32 j) (AesGcmKdec.rev32q c0)) := by
  rw [AesGcmKdec.rev32q_addTop_rev32q, ctrW]
  generalize AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (c0.extractLsb' 96 32) + BitVec.ofNat 32 j) = t
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 64
  · simp [h1, show i < 96 by omega, hi]
  · by_cases h2 : i - 64 < 32
    · simp [h1, h2, show i < 96 by omega, show 64 + (i - 64) = i by omega]
    · simp [h1, h2, show ¬ i < 96 by omega, show i - 64 - 32 = i - 96 by omega]

/-- **The plain kernels' counter.** The block `ctrW c0 j` holds the bytes of `inc_32` applied `j`
times to the initial counter block. -/
theorem ctrW_bytes (c0 : BitVec 128) (j : Nat) :
    leBytes 16 (ctrW c0 j) = bytesOfBlock (incN j (blockOfBytes (leBytes 16 c0))) := by
  rw [ctrW_eq, AesGcmKdec.ctr_bytes]

/-! ## The counter written back to `ivec` -/

/-- The bytes of a 128-bit value are its first twelve bytes and the bytes of its top word. -/
theorem leBytes16_top (v : BitVec 128) :
    leBytes 16 v = (leBytes 16 v).take 12 ++ leBytes 4 (v.extractLsb' 96 32) := by
  apply List.ext_getElem
  · simp [leBytes]
  · intro i h1 h2
    have hi : i < 16 := by simpa [leBytes] using h1
    by_cases h : i < 12
    · rw [List.getElem_append_left (by simp [leBytes]; omega)]; simp
    · rw [List.getElem_append_right (by simp [leBytes]; omega)]
      simp only [leBytes, List.getElem_map, List.getElem_range, List.length_take, List.length_map,
        List.length_range]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp only [BitVec.getLsbD_extractLsb']
      rw [show min 12 16 = 12 by rfl]
      simp only [hb, decide_true, Bool.true_and]
      rw [decide_eq_true (by omega : 8 * (i - 12) + b < 32), Bool.true_and,
        show 96 + (8 * (i - 12) + b) = 8 * i + b by omega]

/-- The top word of `ctrW c0 j` is the byte-reversed counter word. -/
theorem ctrW_top (c0 : BitVec 128) (j : Nat) :
    (ctrW c0 j).extractLsb' 96 32 =
      AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (c0.extractLsb' 96 32) + BitVec.ofNat 32 j) := by
  unfold ctrW
  generalize AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (c0.extractLsb' 96 32) + BitVec.ofNat 32 j) = t
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  simp [show ¬ 96 + i < 64 by omega, show ¬ 96 + i - 64 < 32 by omega,
    show 96 + i - 64 - 32 = i by omega]

theorem ctrW_take12 (c0 : BitVec 128) (j : Nat) :
    (leBytes 16 (ctrW c0 j)).take 12 = (leBytes 16 c0).take 12 := by
  apply List.ext_getElem
  · simp [leBytes]
  · intro i h1 h2
    have hi : i < 12 := by simpa [leBytes] using h1
    simp only [List.getElem_take, leBytes, List.getElem_map, List.getElem_range]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and, ctrW,
      BitVec.getLsbD_append]
    by_cases h : 8 * i + b < 64
    · simp [h]
    · simp [h, show 8 * i + b - 64 < 32 by omega, show 64 + (8 * i + b - 64) = 8 * i + b by omega]

/-- **The counter write-back.** Replacing the last four bytes of `ivec` (bytes of `c0`) by the
bytes of the reversed counter word `bswap32 (bswap32 top + j)` gives the counter block advanced
by `j`. -/
theorem ivec_writeback (c0 : BitVec 128) (j : Nat) :
    (leBytes 16 c0).take 12 ++
        leBytes 4 (AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (c0.extractLsb' 96 32) + BitVec.ofNat 32 j)) =
      bytesOfBlock (incN j (blockOfBytes (leBytes 16 c0))) := by
  rw [← ctrW_bytes, leBytes16_top (ctrW c0 j), ctrW_top, ctrW_take12]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.PInv
/-! # The run's ghost data and memory invariant, shared by the plain kernels (enc and dec, any key)

`LG`: the ghost of one call (buffers, key, message, `H`, `Xi`, `ivec`, the `ivec` register `c0`,
the registers `r0` and `sp0` the loop keeps). `Layout g m0`: what is known of the memory `m0`
before the run. `MemAt g m0 m k`: `m` differs from `m0` only in the first `k` output blocks, which
hold the output. `LG.acc g enc j`: GHASH over the first `j` ciphertext blocks (the output `y` when
encrypting, the input `x` when decrypting). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

theorem y_length (L : Layout g m0) : g.y.length = 16 * g.N := by
  rw [LG.y, AesGcmKdec.gctr_length L.sched g.x g.N _ L.xLen, L.xLen]

/-! ## Reads after the output stores of the interleaved loops -/

end

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainE.EFin
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The final stores of a plain kernel (shared by the encrypt and decrypt kernels)

The last segment stores the last output block at `out + 16 (N - 1)`, the counter word of `ivec`
(`str w12, [x16, #12]`) and `Xi`. From `MemAt (N - 1)`, `end_mem` gives every memory field of
`AtEnd`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D

theorem w32_cells (m : Memory) (a b : BitVec 64) (v : BitVec 32)
    (h : ∀ j, j < 4 → b ≠ a + BitVec.ofNat 64 j) : (m.write32 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  simp only [Memory.write32, Memory.write8, BitVec.add_zero, h0, h1, h2, h3, if_false]

theorem w32_perm (m : Memory) (a b : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).perm b = m.perm b := by
  simp only [Memory.write32, Memory.perm_write8']

theorem w32_in (m : Memory) (a : BitVec 64) (v : BitVec 32) (j : Nat) (hj : j < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 ∧
    (m.write32 a v).isLazyFree (a + BitVec.ofNat 64 j) = false := by
  constructor <;>
  · interval_cases j <;>
    simp (disch := (rw [Ne, BitVec.add_right_inj]; decide)) only [Memory.write32,
      Nat.reduceMul, Memory.read8_write8_ne',
      Memory.read8_write8_same', Memory.isLazyFree_write8_ne', Memory.isLazyFree_write8_same']

theorem wok_write32 (m : Memory) (x : BitVec 64) (v : BitVec 32) : WOk m (m.write32 x v) := by
  unfold Memory.write32
  dsimp only
  exact (((wok_write8 _ _ _).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)

theorem rdbl_congr {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (hc : ∀ j, j < bs.length → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    Readable m' a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := h j hj
  have c := hc j hj
  refine ⟨(read8_cells c).trans h1, ?_, (lazy_cells c).trans h3⟩
  have : m'.perm (a + BitVec.ofNat 64 j) = m.perm (a + BitVec.ofNat 64 j) := by
    simp only [Memory.perm, c]
  rw [this]; exact h2

theorem rd_r {m : Memory} {a : BitVec 64} {n : Nat} (h : Rd m a n) (j : Nat) (hj : j < n) :
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  have := h j 1 (by omega)
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at this
  exact this

theorem rdbl_w128_self (m : Memory) (a : BitVec 64) (v : BitVec 128)
    (hr : ∀ j, j < 16 → (m.perm (a + BitVec.ofNat 64 j)).r = true) :
    Readable (m.write128 a v) a (leBytes 16 v) := by
  intro j hj
  have hj' : j < 16 := by simpa [leBytes] using hj
  obtain ⟨w1, w2⟩ := w128_in m a v j hj'
  refine ⟨?_, by rw [w128_perm]; exact hr j hj', w2⟩
  rw [w1, leBytes_getElem]

section
variable {g : LG} {m0 : Memory}

/-- **The final stores.** -/
theorem end_mem_pf_oai (L : Layout g m0) {m : Memory} (M : MemAt g m0 m (g.N - 1)) (hN : 1 ≤ g.N)
    (enc : Bool) (v X : BitVec 128) (w : BitVec 64)
    (hv : leBytes 16 v = (g.y.drop (16 * (g.N - 1))).take 16)
    (hw : w.truncate 32 = AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (g.c0.extractLsb' 96 32) +
      BitVec.ofNat 32 g.N))
    (hX : leBytes 16 X = bytesOfBlock (g.acc enc g.N))
    (m' : Memory) (hm' : m' = Memory.write128 (Memory.writeSized (Memory.write128 m
      (g.out + BitVec.ofNat 64 (16 * (g.N - 1))) v) .W32 (g.ivP + 0x000000000000000c#64) w) g.xiP X) :
    (∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
      (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ g.ivP + BitVec.ofNat 64 j) →
      m'.cells a = m0.cells a) ∧
    (∀ a, m'.perm a = m0.perm a) ∧ WOk m0 m' ∧ Readable m' g.out g.y ∧
    Readable m' g.xiP (bytesOfBlock (g.acc enc g.N)) ∧
    Readable m' g.ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb))) := by
  subst hm'
  have hb := L.bound
  have hy := y_length L
  generalize hm1 : Memory.write128 m (g.out + BitVec.ofNat 64 (16 * (g.N - 1))) v = m1
  have Mo : MemAt g m0 m1 g.N := by
    have := memAt_wb_pf L M (m' := m1) (n := 1) (by omega) (fun _ => v)
      (by rw [← hm1]; simp [writeBlocks]) (fun i hi => by
        obtain rfl : i = 0 := by omega
        simpa using hv)
    rwa [show g.N - 1 + 1 = g.N by omega] at this
  have e12 : g.ivP + 0x000000000000000c#64 = g.ivP + BitVec.ofNat 64 12 := rfl
  generalize hW : w.truncate 32 = W at hw
  have hm2 : Memory.writeSized m1 .W32 (g.ivP + 0x000000000000000c#64) w =
      m1.write32 (g.ivP + BitVec.ofNat 64 12) W := by rw [← hW]; rfl
  rw [hm2]
  generalize hm2' : m1.write32 (g.ivP + BitVec.ofNat 64 12) W = m2
  -- cells of `m2` away from the counter word
  have c2 : ∀ a, (∀ j, j < 16 → a ≠ g.ivP + BitVec.ofNat 64 j) → m2.cells a = m1.cells a := by
    intro a ha
    rw [← hm2', w32_cells _ _ _ _ fun j hj => by rw [add_add_ofNat]; exact ha _ (by omega)]
  have p2 : ∀ a, m2.perm a = m0.perm a := by
    intro a; rw [← hm2', w32_perm]; exact Mo.perm a
  refine ⟨fun a hO hX' hI => ?_, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rw [w128_cells _ _ _ _ fun j hj => hX' j hj, c2 a hI]
    exact Mo.frame a hO
  · rw [w128_perm]; exact p2 a
  · rw [← hm2']
    exact (Mo.wok.trans (wok_write32 _ _ _)).trans (wok_write128 _ _ _)
  · have W := Mo.written
    rw [List.take_of_length_le (by omega)] at W
    refine rdbl_congr W fun j hj => ?_
    rw [hy] at hj
    rw [w128_cells _ _ _ _ fun t ht e => L.tabD t (by omega) (Or.inl ht) j hj e.symm,
      c2 _ fun t ht e => L.ivD t ht j hj e.symm]
  · rw [← hX]
    exact rdbl_w128_self _ _ _ fun j hj => by rw [p2]; exact (rd_r L.xiR j hj).1
  · rw [← L.c0_iv, ← ivec_writeback, ← hw]
    intro j hj
    have hj16 : j < 16 := by simpa [leBytes] using hj
    have cx : (m2.write128 g.xiP X).cells (g.ivP + BitVec.ofNat 64 j) =
        m2.cells (g.ivP + BitVec.ofNat 64 j) :=
      w128_cells _ _ _ _ fun t ht e => L.xiv t j ht hj16 e.symm
    refine ⟨?_, by rw [w128_perm, p2]; exact (rd_r L.ivR j hj16).1, ?_⟩
    · rw [read8_cells cx]
      by_cases h12 : j < 12
      · have c : m2.cells (g.ivP + BitVec.ofNat 64 j) = m0.cells (g.ivP + BitVec.ofNat 64 j) := by
          rw [← hm2', w32_cells _ _ _ _ fun t ht => by
            rw [add_add_ofNat]; exact off_ne _ (by omega) (by omega) (by omega)]
          exact Mo.frame _ fun t ht => L.ivD j hj16 t ht
        rw [read8_cells c, List.getElem_append_left (by simp [leBytes]; omega),
          List.getElem_take, leBytes_getElem, L.c0, read128_byte _ _ _ hj16]
      · obtain ⟨t, ht, rfl⟩ : ∃ t, t < 4 ∧ j = 12 + t := ⟨j - 12, by omega, by omega⟩
        rw [← add_add_ofNat, ← hm2', (w32_in m1 _ W t ht).1,
          List.getElem_append_right (by simp [leBytes])]
        rw [leBytes_getElem]
        congr 2
        simp [leBytes]
    · rw [lazy_cells cx]
      by_cases h12 : j < 12
      · have c : m2.cells (g.ivP + BitVec.ofNat 64 j) = m0.cells (g.ivP + BitVec.ofNat 64 j) := by
          rw [← hm2', w32_cells _ _ _ _ fun t ht => by
            rw [add_add_ofNat]; exact off_ne _ (by omega) (by omega) (by omega)]
          exact Mo.frame _ fun t ht => L.ivD j hj16 t ht
        rw [lazy_cells c]; exact (rd_r L.ivR j hj16).2
      · obtain ⟨t, ht, rfl⟩ : ∃ t, t < 4 ∧ j = 12 + t := ⟨j - 12, by omega, by omega⟩
        rw [← add_add_ofNat, ← hm2']
        exact (w32_in m1 _ W t ht).2

end

end AesGcmPlain
end

theorem solution : type_of% @AesGcmPlain.end_mem_pf_oai := @AesGcmPlain.end_mem_pf_oai
