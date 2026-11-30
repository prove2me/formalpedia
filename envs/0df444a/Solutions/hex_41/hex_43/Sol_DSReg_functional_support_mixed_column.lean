-- Prove2me | solution 1 for DSReg.functional_support_mixed_column
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:06:43.872794+00:00
-- url     : https://prove2.me/submissions/650ecba0-58fa-49ca-9694-43d0ad4c67e0

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d p : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (g : (Fin d → ℝ) → Fin p → ℝ)
    (hdiff : ∀ᵐ z ∂μ, DifferentiableAt ℝ g z) (hmeas : ∀ r i, Measurable fun z => depJac g z r i)
    (hfnc : FunctionalNoCancellation μ (depJac g))
    (U : Matrix (Fin d) (Fin d) ℝ) (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin d) :
    aeSupport μ (fun z r => (depJac g z * U) r j) =
      ⋃ i ∈ {i : Fin d | U i j ≠ 0}, footprint μ (depJac g) i := by
  classical
  have inactive (f : (Fin d → ℝ) → ℝ) : ¬IsActive μ f ↔ ∀ᵐ z ∂μ, f z = 0 := by
    simp only [IsActive, not_lt, nonpos_iff_eq_zero, ae_iff]
  ext r
  let active := activeRow μ (depJac g) r
  let c := fun i : Fin d => if i ∈ active then U i j else 0
  have outside : ∀ᵐ z ∂μ, ∀ i, i ∉ active → depJac g z r i = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i ∈ active
    · exact Filter.Eventually.of_forall (by simp [hi])
    · have hz := (inactive (fun z => depJac g z r i)).mp hi
      filter_upwards [hz] with z hz using fun _ => hz
  have sum_eq : ∀ᵐ z ∂μ, ∑ i, c i * depJac g z r i = (depJac g z * U) r j := by
    filter_upwards [outside] with z hz
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ active
    · simp [c, hi, mul_comm]
    · simp [c, hi, hz i hi]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  change IsActive μ (fun z => (depJac g z * U) r j) ↔ ∃ i, U i j ≠ 0 ∧ i ∈ active
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hc : ∀ i, c i = 0 := by
      intro i
      by_cases hi : i ∈ active
      · have hu : U i j = 0 := by by_contra hu; exact hn i hu hi
        simp [c, hi, hu]
      · simp [c, hi]
    apply ((inactive _).mpr ?_) h
    filter_upwards [sum_eq] with z hz
    rw [← hz]
    simp [hc]
  · rintro ⟨i, hu, hi⟩
    by_contra hn
    have hz := (inactive _).mp hn
    have hzero := hfnc r c (fun k hk => by simp [c, show k ∉ active from hk]) (by filter_upwards [sum_eq, hz] with z h1 h2 using h1.trans h2) i
    exact hu (by simpa [c, hi] using hzero)

end DSReg
