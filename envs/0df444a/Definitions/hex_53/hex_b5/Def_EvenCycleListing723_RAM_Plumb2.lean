-- Prove2me | Definitions.hex_53.hex_b5.Def_EvenCycleListing723_RAM_Plumb2
-- name    : EvenCycleListing723_RAM_Plumb2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:16:35.988521+00:00
-- url     : https://prove2.me/theorems/53b5286b-8f9e-43e8-a5d7-286b55b71f1d
-- title:
--   Word-RAM plumbing II: the output copy loop code
-- statement:
--   Signed word encoding facts ($\mathrm{toInt}(\mathrm{ofInt}\,v)=v$ in range) and the raw word-RAM code of a strided copy loop that moves an output block $B, B+S, \dots, B+S(N-1)$ to the cells $-1,\dots,-N$.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_95.hex_f4.Def_EvenCycleListing723_RAM_Plumb1

set_option autoImplicit false

namespace ECL
open EndStatement

abbrev wd (W : ℕ) (v : ℤ) : BitVec W := BitVec.ofInt W v

def InR (W : ℕ) (v : ℤ) : Prop := -(2 : ℤ) ^ W ≤ 2 * v ∧ 2 * v < (2 : ℤ) ^ W

theorem toInt_wd {W : ℕ} {v : ℤ} (h : InR W v) : (wd W v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two <;> · unfold InR at h; push_cast; omega

/-- The copy loop, placed at position `L`: copies cells `B + S*i` (i < N; B = [0], N = [1], S = [2]) to
the cells `-1, …, -N`. Registers: cells 3..9. -/
def copyCode (L : ℕ) : List Instr :=
  [.one 3, .sub 4 3 3, .sub 5 4 3, .add 6 0 4, .add 7 1 4, .add 8 5 4,
   .sub 9 7 3, .bltz 9 (L + 14), .load 9 6, .store 8 9, .add 6 6 2, .sub 8 8 3, .sub 7 7 3,
   .bltz 5 (L + 6), .accept]

theorem getD_copy (P : List Instr) (i : ℕ) :
    (P ++ copyCode P.length).getD (P.length + i) .reject = (copyCode P.length).getD i .reject := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

end ECL

namespace ECL
open EndStatement

theorem wd_add {W : ℕ} (x y : ℤ) : wd W x + wd W y = wd W (x + y) := (BitVec.ofInt_add x y).symm
theorem wd_sub {W : ℕ} (x y : ℤ) : wd W x - wd W y = wd W (x - y) := by
  unfold wd
  rw [sub_eq_add_neg x y, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
theorem wd_one {W : ℕ} : (1 : BitVec W) = wd W 1 := by
  simp [wd]

/-- One step of exec at a non-halting, non-jumping instruction. -/
theorem exec_step_write {W : ℕ} (P : List Instr) (t pc : ℕ) (m : ℤ → BitVec W) :
    exec P (t + 1) pc m = exec P (t + 1) pc m := rfl

section copy
variable {W : ℕ} (P : List Instr)

theorem getD_copy' (i : ℕ) (hi : i < 15) :
    (P ++ copyCode P.length).getD (P.length + i) .reject = (copyCode P.length)[i]'(by simp [copyCode]; omega) := by
  rw [getD_copy]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [copyCode]; omega : i < (copyCode P.length).length)]

end copy
end ECL


