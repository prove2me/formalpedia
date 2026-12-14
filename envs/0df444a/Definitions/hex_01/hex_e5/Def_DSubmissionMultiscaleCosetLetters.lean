-- Prove2me | Definitions.hex_01.hex_e5.Def_DSubmissionMultiscaleCosetLetters
-- name    : DSubmissionMultiscaleCosetLetters
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:41:03.363678+00:00
-- url     : https://prove2.me/theorems/01e5ff90-3f7f-5fff-8f0f-f7695bc2d57b
-- title:
--   D module Submission.Multiscale.CosetLetters
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a5.hex_67.Def_DSubmissionReelMachinery

set_option autoImplicit false

/-! # Coset coordinates of one letter

For a nonzero form `ℓ ∈ F₂^r` and a bit `a`, the letters `y` with `dot ℓ y = a` form an affine
hyperplane. `ins ℓ a` parametrizes it by `F₂^(r-1)`: put the bits of `x` around the pivot (the
first one bit of `ℓ`), and choose the pivot bit so that the dot equals `a`. `drop` deletes the
pivot bit and inverts `ins` on the hyperplane.

In letter codes (bit `i` of the code is the value at `i`), with `j = pivot ℓ`, the lowest set bit of
the form code: `spread j x = x % 2^j + 2^(j+1)·(x / 2^j)`, `drop j z = z % 2^j + 2^j·(z / 2^(j+1))`,
and `ins ℓ a x = spread + 2^j·(a xor parity(ℓ AND spread))`. -/

namespace Multiscale.Coset
open OAI.PowerSaving.Binary Finset

variable {r : ℕ}

/-- Read bit `k`, zero out of range. -/
def get {n : ℕ} (x : Space (Fin n)) (k : ℕ) : F := if h : k < n then x ⟨k, h⟩ else 0

/-- The first one bit of a form (zero if none). -/
def pivot (ℓ : Space (Fin r)) : ℕ := (((List.finRange r).find? fun i => ℓ i ≠ 0).map Fin.val).getD 0

/-- Insert a zero bit at `j`. -/
def spread (j : ℕ) (x : Space (Fin (r - 1))) : Space (Fin r) := fun i =>
  if i.val = j then 0 else if i.val < j then get x i.val else get x (i.val - 1)

/-- Delete bit `j`. -/
def drop (j : ℕ) (z : Space (Fin r)) : Space (Fin (r - 1)) := fun i =>
  if i.val < j then get z i.val else get z (i.val + 1)

/-- The letter of the hyperplane `dot ℓ · = a` with coordinates `x`. -/
def ins (ℓ : Space (Fin r)) (a : F) (x : Space (Fin (r - 1))) : Space (Fin r) := fun i =>
  if i.val = pivot ℓ then a + dot ℓ (spread (pivot ℓ) x) else spread (pivot ℓ) x i

theorem get_add {n : ℕ} (x y : Space (Fin n)) (k : ℕ) : get (x + y) k = get x k + get y k := by
  unfold get; split_ifs <;> simp

theorem get_of_lt {n : ℕ} (x : Space (Fin n)) (k : ℕ) (h : k < n) : get x k = x ⟨k, h⟩ := by
  simp [get, h]

theorem get_fin {n : ℕ} (x : Space (Fin n)) (i : Fin n) : get x i.val = x i := by
  simp [get, i.isLt]

theorem pivot_spec (ℓ : Space (Fin r)) (hℓ : ℓ ≠ 0) :
    ∃ h : pivot ℓ < r, ℓ ⟨pivot ℓ, h⟩ = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ℓ i ≠ 0 := by
    by_contra h; push Not at h; exact hℓ (funext h)
  have hs : ((List.finRange r).find? fun i => ℓ i ≠ 0).isSome := by
    rw [List.find?_isSome]
    exact ⟨i, List.mem_finRange i, by simpa using hi⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  have hq' := List.find?_some hq
  have hp : pivot ℓ = q.val := by unfold pivot; rw [hq]; rfl
  refine ⟨hp ▸ q.isLt, ?_⟩
  have : (⟨pivot ℓ, hp ▸ q.isLt⟩ : Fin r) = q := Fin.ext hp
  rw [this]
  have h0 : ℓ q ≠ 0 := by simpa using hq'
  revert h0; generalize ℓ q = c; revert c; decide

theorem spread_add (j : ℕ) (x y : Space (Fin (r - 1))) :
    spread j (x + y) = spread j x + spread j y := by
  funext i; simp only [spread, Pi.add_apply]; split_ifs <;> simp [get_add]

theorem spread_pivot (j : ℕ) (x : Space (Fin (r - 1))) (i : Fin r) (h : i.val = j) :
    spread j x i = 0 := by simp [spread, h]

theorem spread_lt (j : ℕ) (x : Space (Fin (r - 1))) (i : Fin r) (h : i.val < j) :
    spread j x i = get x i.val := by
  simp only [spread]; rw [if_neg (by omega), if_pos h]

theorem spread_gt (j : ℕ) (x : Space (Fin (r - 1))) (i : Fin r) (h : j < i.val) :
    spread j x i = get x (i.val - 1) := by
  simp only [spread]; rw [if_neg (by omega), if_neg (by omega)]

theorem ins_ne (ℓ : Space (Fin r)) (a : F) (x : Space (Fin (r - 1))) (i : Fin r)
    (h : i.val ≠ pivot ℓ) : ins ℓ a x i = spread (pivot ℓ) x i := by
  simp only [ins]; rw [if_neg h]

/-- `ins` is `spread` plus the pivot correction. -/
theorem ins_eq (ℓ : Space (Fin r)) (hℓ : ℓ ≠ 0) (a : F) (x : Space (Fin (r - 1))) :
    ins ℓ a x = spread (pivot ℓ) x +
      (a + dot ℓ (spread (pivot ℓ) x)) • eu (⟨pivot ℓ, (pivot_spec ℓ hℓ).1⟩ : Fin r) := by
  funext i
  simp only [ins, Pi.add_apply, Pi.smul_apply, eu, smul_eq_mul]
  by_cases hi : i.val = pivot ℓ
  · have : (⟨pivot ℓ, (pivot_spec ℓ hℓ).1⟩ : Fin r) = i := Fin.ext hi.symm
    rw [if_pos hi, if_pos this, spread_pivot _ _ _ hi]; ring
  · have : (⟨pivot ℓ, (pivot_spec ℓ hℓ).1⟩ : Fin r) ≠ i := fun h => hi (by rw [← h])
    rw [if_neg hi, if_neg this]; ring

theorem dot_ins (ℓ : Space (Fin r)) (hℓ : ℓ ≠ 0) (a : F) (x : Space (Fin (r - 1))) :
    dot ℓ (ins ℓ a x) = a := by
  rw [ins_eq ℓ hℓ, dot_add_right, dot_smul_right, dot_eu_right, (pivot_spec ℓ hℓ).2]
  generalize dot ℓ (spread (pivot ℓ) x) = c
  revert a c; decide

theorem drop_ins (ℓ : Space (Fin r)) (a : F) (x : Space (Fin (r - 1))) :
    drop (pivot ℓ) (ins ℓ a x) = x := by
  funext i
  have hi := i.isLt
  simp only [drop]
  by_cases h : i.val < pivot ℓ
  · rw [if_pos h, get_of_lt _ _ (by omega), ins_ne _ _ _ _ (by simp; omega),
      spread_lt _ _ _ (by simpa using h), get_fin]
  · rw [if_neg h, get_of_lt _ _ (by omega), ins_ne _ _ _ _ (by simp; omega),
      spread_gt _ _ _ (by simp; omega)]
    simp only [Nat.add_sub_cancel]; exact get_fin x i

theorem spread_drop (ℓ : Space (Fin r)) (hℓ : ℓ ≠ 0) (z : Space (Fin r)) :
    spread (pivot ℓ) (drop (pivot ℓ) z) =
      z + z ⟨pivot ℓ, (pivot_spec ℓ hℓ).1⟩ • eu (⟨pivot ℓ, (pivot_spec ℓ hℓ).1⟩ : Fin r) := by
  have hj := (pivot_spec ℓ hℓ).1
  funext i
  have hi := i.isLt
  simp only [Pi.add_apply, Pi.smul_apply, eu, smul_eq_mul]
  by_cases hij : i.val = pivot ℓ
  · have : (⟨pivot ℓ, hj⟩ : Fin r) = i := Fin.ext hij.symm
    rw [spread_pivot _ _ _ hij, if_pos this, this, mul_one]
    exact (cancel (z i)).symm
  · have : (⟨pivot ℓ, hj⟩ : Fin r) ≠ i := fun h => hij (by rw [← h])
    rw [if_neg this, mul_zero, add_zero]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [spread_lt _ _ _ h, get_of_lt _ _ (by omega)]
      simp only [drop]; rw [if_pos h, get_fin]
    · rw [spread_gt _ _ _ h, get_of_lt _ _ (by omega)]
      simp only [drop]
      rw [if_neg (by omega), show i.val - 1 + 1 = i.val by omega, get_fin]

theorem ins_drop (ℓ : Space (Fin r)) (hℓ : ℓ ≠ 0) (a : F) (z : Space (Fin r)) (hz : dot ℓ z = a) :
    ins ℓ a (drop (pivot ℓ) z) = z := by
  rw [ins_eq ℓ hℓ, spread_drop ℓ hℓ, dot_add_right, dot_smul_right, dot_eu_right,
    (pivot_spec ℓ hℓ).2, hz, mul_one]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  generalize z ⟨pivot ℓ, (pivot_spec ℓ hℓ).1⟩ = c
  generalize eu (⟨pivot ℓ, (pivot_spec ℓ hℓ).1⟩ : Fin r) i = e
  generalize z i = y
  clear hz
  revert c e y; revert a; decide

theorem ins_add (ℓ : Space (Fin r)) (a a' : F) (x x' : Space (Fin (r - 1))) :
    ins ℓ a x + ins ℓ a' x' = ins ℓ (a + a') (x + x') := by
  funext i
  simp only [ins, Pi.add_apply, spread_add, dot_add_right]
  split_ifs
  · ring
  · rfl

end Multiscale.Coset


