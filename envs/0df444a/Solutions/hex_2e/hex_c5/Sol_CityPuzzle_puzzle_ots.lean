-- Prove2me | solution 1 for CityPuzzle.puzzle_ots
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:01:28.814253+00:00
-- url     : https://prove2.me/submissions/9228e6c8-19d3-4b5d-a5d5-4121d6a59c6c

import Mathlib
import Definitions.hex_a8.hex_ab.Def_CityPuzzle

open scoped BigOperators

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace CityPuzzleSol4
open CityPuzzle

variable {S K : Type} [Fintype S] [Fintype K] [DecidableEq K] [Inhabited K]

lemma q_pair (F : LForger S K) (hF : F.IsValid) (x : S × S) (β : Bool) :
    ∑ m, (F.q x (m, β) + F.q x (m, !β)) = 1 := by
  have h := (hF.1 x).2
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib] at h
  cases β <;> simp <;> linarith

lemma kernel (P : Puzzle S K) (hP : P.IsValid) (F : LForger S K) (hF : F.IsValid) :
    IsKernel (lamportInv P F) := by
  intro s
  refine ⟨fun k' => ?_, ?_⟩
  · unfold lamportInv
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun pt _ =>
      mul_nonneg (hP.1.1 pt) (Finset.sum_nonneg fun m _ => add_nonneg
        (mul_nonneg ((hF.1 _).1 _) ((hF.2 _ _).1 _)) (mul_nonneg ((hF.1 _).1 _) ?_)))
    split_ifs <;> norm_num
  · unfold lamportInv
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ β : Bool, ∑ k' : K, ∑ pt : S × K, P.samp pt * ∑ m : F.Mem,
        (F.q (plant β pt.1 s) (m, β) * F.f m pt.2 k' +
          F.q (plant β pt.1 s) (m, !β) * (if k' = default then 1 else 0)) = 1 := by
      intro β
      rw [Finset.sum_comm]
      have h2 : ∀ pt : S × K, ∑ k' : K, P.samp pt * ∑ m : F.Mem,
          (F.q (plant β pt.1 s) (m, β) * F.f m pt.2 k' +
            F.q (plant β pt.1 s) (m, !β) * (if k' = default then 1 else 0)) = P.samp pt := by
        intro pt
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, (hF.2 _ _).2, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, mul_one]
        rw [← Finset.sum_add_distrib, q_pair F hF, mul_one]
      simp only [h2, hP.1.2]
    simp only [this]
    simp

lemma lam_eq (P : Puzzle S K) (F : LForger S K) : lamportAdv P F =
    (∑ p₀ : S × K, ∑ p₁ : S × K, P.samp p₀ * P.samp p₁ * ∑ m, F.q (p₀.1, p₁.1) (m, false) *
      ∑ σ, F.f m p₀.2 σ * P.ver σ p₁.1) +
    (∑ p₀ : S × K, ∑ p₁ : S × K, P.samp p₀ * P.samp p₁ * ∑ m, F.q (p₀.1, p₁.1) (m, true) *
      ∑ σ, F.f m p₁.2 σ * P.ver σ p₀.1) := by
  unfold lamportAdv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₀ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p₁ _ => ?_
  rw [← mul_add]
  congr 1
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [slot]
  ring

/-- the β-term of the reduction's success -/
noncomputable def V (P : Puzzle S K) (F : LForger S K) (β : Bool) : ℝ :=
  ∑ p : S × K, ∑ pt : S × K, P.samp p * P.samp pt *
    ∑ m, F.q (plant β pt.1 p.1) (m, β) * ∑ σ, F.f m pt.2 σ * P.ver σ p.1

lemma lam_eq2 (P : Puzzle S K) (F : LForger S K) : lamportAdv P F = V P F false + V P F true := by
  rw [lam_eq]
  unfold V
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₀ _ => ?_
    simp only [plant, Bool.false_eq_true, ↓reduceIte]; ring

lemma puz_ge (P : Puzzle S K) (hP : P.IsValid) (F : LForger S K) (hF : F.IsValid) :
    V P F false + V P F true ≤ 2 * puzAdv P (lamportInv P F) := by
  let J : S → K → ℝ := fun s k' => (1 / 2 : ℝ) * ∑ β : Bool, ∑ pt : S × K, P.samp pt *
    ∑ m : F.Mem, F.q (plant β pt.1 s) (m, β) * F.f m pt.2 k'
  have hJ : ∀ s k', J s k' ≤ lamportInv P F s k' := by
    intro s k'
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun pt _ =>
      mul_le_mul_of_nonneg_left ?_ (hP.1.1 pt)
    refine Finset.sum_le_sum fun m _ => le_add_of_nonneg_right (mul_nonneg ((hF.1 _).1 _) ?_)
    split_ifs <;> norm_num
  have hle : ∑ p : S × K, P.samp p * ∑ k', J p.1 k' * P.ver k' p.1 ≤
      puzAdv P (lamportInv P F) :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_right (hJ _ _) (hP.2 _ _).1)
      (hP.1.1 p)
  have heq : 2 * ∑ p : S × K, P.samp p * ∑ k', J p.1 k' * P.ver k' p.1 =
      ∑ β : Bool, V P F β := by
    unfold V
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [J, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun pt _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  rw [Fintype.sum_bool] at heq
  linarith

lemma bound (P : Puzzle S K) (hP : P.IsValid) (F : LForger S K) (hF : F.IsValid) :
    lamportAdv P F ≤ 2 * puzAdv P (lamportInv P F) := by
  rw [lam_eq2]; exact puz_ge P hP F hF

end CityPuzzleSol4

open CityPuzzle in
theorem solution {S K : Type} [Fintype S] [Fintype K] [DecidableEq K] [Inhabited K]
    (P : Puzzle S K) (hP : P.IsValid) (F : LForger S K) (hF : F.IsValid) :
    IsKernel (lamportInv P F) ∧ lamportAdv P F ≤ 2 * puzAdv P (lamportInv P F) :=
  ⟨CityPuzzleSol4.kernel P hP F hF, CityPuzzleSol4.bound P hP F hF⟩

#print axioms solution
