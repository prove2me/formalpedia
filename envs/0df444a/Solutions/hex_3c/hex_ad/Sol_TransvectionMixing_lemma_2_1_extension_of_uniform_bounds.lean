-- Prove2me | solution 1 for TransvectionMixing.lemma_2_1_extension_of_uniform_bounds
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:47:37.149759+00:00
-- url     : https://prove2.me/submissions/1730775b-a546-4eda-9167-a79a299f6fb3

import Mathlib
import Definitions.hex_a8.hex_61.Def_mm_basic
import Definitions.hex_75.hex_b7.Def_mm_mixing

open scoped ENNReal

namespace P2M_3caddaf4

lemma pow_entry_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : MarkovMixing.IsStochastic P) :
    ∀ t : ℕ, ∀ x y, 0 ≤ (P ^ t) x y := by
  intro t
  induction t with
  | zero =>
    intro x y
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ n ih =>
    intro x y
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg (fun z _ => mul_nonneg (hP.1 x z) (ih z y))

lemma part_one {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : MarkovMixing.IsStochastic P) (c : V → ℝ≥0∞) :
    Antitone (fun t : ℕ => ⨆ x : V, ∑ y : V, ENNReal.ofReal ((P ^ t) x y) * c y) := by
  have hnn := pow_entry_nonneg P hP
  apply antitone_nat_of_succ_le
  intro t
  apply iSup_le
  intro x
  have key : ∀ y, ENNReal.ofReal ((P ^ (t+1)) x y)
      = ∑ z, ENNReal.ofReal (P x z) * ENNReal.ofReal ((P ^ t) z y) := by
    intro y
    rw [pow_succ', Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg]
    · apply Finset.sum_congr rfl
      intro z _
      rw [ENNReal.ofReal_mul (hP.1 x z)]
    · intro z _
      exact mul_nonneg (hP.1 x z) (hnn t z y)
  calc ∑ y, ENNReal.ofReal ((P ^ (t+1)) x y) * c y
      = ∑ y, ∑ z, ENNReal.ofReal (P x z) * (ENNReal.ofReal ((P ^ t) z y) * c y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [key, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro z _
        rw [mul_assoc]
    _ = ∑ z, ENNReal.ofReal (P x z) * ∑ y, ENNReal.ofReal ((P ^ t) z y) * c y := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
    _ ≤ ∑ z, ENNReal.ofReal (P x z) *
          ⨆ x' : V, ∑ y, ENNReal.ofReal ((P ^ t) x' y) * c y := by
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_mul_right
          (le_iSup (fun x' => ∑ y, ENNReal.ofReal ((P ^ t) x' y) * c y) z) _
    _ = ⨆ x' : V, ∑ y, ENNReal.ofReal ((P ^ t) x' y) * c y := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun z _ => hP.1 x z), hP.2 x,
          ENNReal.ofReal_one, one_mul]

lemma part_two {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : MarkovMixing.IsStochastic P) (π : V → ℝ) :
    Antitone (fun t : ℕ => MarkovMixing.distStationary P π t) := by
  have hnn0 : ∀ t, 0 ≤ MarkovMixing.distStationary P π t := by
    intro t
    unfold MarkovMixing.distStationary
    apply Real.iSup_nonneg
    intro x
    unfold MarkovMixing.tvDist
    apply Real.iSup_nonneg
    intro A
    exact abs_nonneg _
  have hle : ∀ t z (A : Finset V),
      |∑ y ∈ A, (P ^ t) z y - ∑ y ∈ A, π y| ≤ MarkovMixing.distStationary P π t := by
    intro t z A
    calc |∑ y ∈ A, (P ^ t) z y - ∑ y ∈ A, π y|
        ≤ MarkovMixing.tvDist (MarkovMixing.rowDist P t z) π := by
          unfold MarkovMixing.tvDist MarkovMixing.rowDist
          exact le_ciSup (f := fun A : Finset V => |∑ y ∈ A, (P ^ t) z y - ∑ y ∈ A, π y|)
            (Set.finite_range _).bddAbove A
      _ ≤ MarkovMixing.distStationary P π t := by
          unfold MarkovMixing.distStationary
          exact le_ciSup (f := fun x => MarkovMixing.tvDist (MarkovMixing.rowDist P t x) π)
            (Set.finite_range _).bddAbove z
  apply antitone_nat_of_succ_le
  intro t
  have hdef : MarkovMixing.distStationary P π (t+1)
      = ⨆ x, ⨆ A : Finset V, |∑ y ∈ A, (P ^ (t+1)) x y - ∑ y ∈ A, π y| := rfl
  show MarkovMixing.distStationary P π (t+1) ≤ MarkovMixing.distStationary P π t
  rw [hdef]
  apply Real.iSup_le _ (hnn0 t)
  intro x
  apply Real.iSup_le _ (hnn0 t)
  intro A
  have h1 : ∑ y ∈ A, (P ^ (t+1)) x y - ∑ y ∈ A, π y
      = ∑ z, P x z * (∑ y ∈ A, (P ^ t) z y - ∑ y ∈ A, π y) := by
    have e1 : ∑ y ∈ A, (P ^ (t+1)) x y = ∑ z, P x z * ∑ y ∈ A, (P ^ t) z y := by
      simp only [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum]
    have e2 : ∑ y ∈ A, π y = ∑ z, P x z * ∑ y ∈ A, π y := by
      rw [← Finset.sum_mul, hP.2 x, one_mul]
    conv_lhs => rw [e1, e2]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [mul_sub]
  rw [h1]
  calc |∑ z, P x z * (∑ y ∈ A, (P ^ t) z y - ∑ y ∈ A, π y)|
      ≤ ∑ z, |P x z * (∑ y ∈ A, (P ^ t) z y - ∑ y ∈ A, π y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, P x z * |∑ y ∈ A, (P ^ t) z y - ∑ y ∈ A, π y| := by
        apply Finset.sum_congr rfl
        intro z _
        rw [abs_mul, abs_of_nonneg (hP.1 x z)]
    _ ≤ ∑ z, P x z * MarkovMixing.distStationary P π t := by
        apply Finset.sum_le_sum
        intro z _
        exact mul_le_mul_of_nonneg_left (hle t z A) (hP.1 x z)
    _ = MarkovMixing.distStationary P π t := by
        rw [← Finset.sum_mul, hP.2 x, one_mul]

end P2M_3caddaf4

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (hP : MarkovMixing.IsStochastic P) (π : V → ℝ)
    (hπ : MarkovMixing.IsStationary P π) :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (Φ : V → Ω → ℝ≥0∞),
        Antitone (fun t : ℕ => ⨆ x : V,
          ∑ y : V, ENNReal.ofReal ((P ^ t) x y) * ∫⁻ r, Φ y r ∂μ)) ∧
      Antitone (fun t : ℕ => MarkovMixing.distStationary P π t) := by
  refine ⟨?_, P2M_3caddaf4.part_two P hP π⟩
  intro Ω _ μ _ Φ
  exact P2M_3caddaf4.part_one P hP (fun y => ∫⁻ r, Φ y r ∂μ)

