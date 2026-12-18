-- Prove2me | solution 1 for DelegUnique.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:58:37.073248+00:00
-- url     : https://prove2.me/submissions/b1e9eabf-4b6f-419f-90c7-aaeec1532b2f

import Mathlib
import Definitions.hex_6b.hex_d1.Def_DelegUnique_measCCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
import Definitions.hex_c5.hex_81.Def_DelegUnique_contestUtility

open MeasureTheory DelegUnique

theorem solution (p : Fin 2 → (Fin 2 → Effort) → ℝ) (v : Fin 2 → ℝ)
    (c : Fin 2 → Effort → ℝ) (hp : ∀ a, p 0 a + p 1 a = 1) (hv : ∀ i, 0 < v i)
    (aStar : Fin 2 → Effort) (hNE : IsStrictNE (contestUtility p v c) aStar) :
    measCCE (contestUtility p v c) = {Measure.dirac aStar} := by
  classical
  set u := contestUtility p v c with hu
  have hle : ∀ (i : Fin 2) (b : Effort), u i (Function.update aStar i b) ≤ u i aStar := by
    intro i b
    by_cases hb : b = aStar i
    · subst hb; simp
    · exact (hNE i b hb).le
  -- the combined deviation gain
  let X : (Fin 2 → Effort) → ℝ := fun a =>
    v 1 * (u 0 (Function.update a 0 (aStar 0)) - u 0 a) +
      v 0 * (u 1 (Function.update a 1 (aStar 1)) - u 1 a)
  have hX : ∀ a, X a = v 0 * (u 1 aStar - u 1 (Function.update aStar 1 (a 1))) +
      v 1 * (u 0 aStar - u 0 (Function.update aStar 0 (a 0))) := by
    intro a
    have e1 : Function.update a 0 (aStar 0) = Function.update aStar 1 (a 1) := by
      funext i; fin_cases i <;> simp
    have e2 : Function.update a 1 (aStar 1) = Function.update aStar 0 (a 0) := by
      funext i; fin_cases i <;> simp
    simp only [X, e1, e2, hu, contestUtility]
    have q1 := hp (Function.update aStar 1 (a 1))
    have q2 := hp (Function.update aStar 0 (a 0))
    have q3 := hp a
    have q4 := hp aStar
    simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      not_false_eq_true, Function.update_of_ne, OfNat.ofNat_ne_one, one_ne_zero, zero_ne_one]
    linear_combination (v 0 * v 1) * (q1 + q2 - q3 - q4)
  have hXnn : ∀ a, 0 ≤ X a := by
    intro a
    rw [hX]
    have := hle 1 (a 1); have := hle 0 (a 0)
    have := hv 0; have := hv 1
    positivity
  have hXpos : ∀ a, a ≠ aStar → 0 < X a := by
    intro a ha
    rw [hX]
    have h0 := hle 0 (a 0); have h1 := hle 1 (a 1)
    have := hv 0; have := hv 1
    by_cases hc0 : a 0 = aStar 0
    · have hc1 : a 1 ≠ aStar 1 := by
        intro hc1; apply ha; funext i; fin_cases i
        · exact hc0
        · exact hc1
      have := hNE 1 (a 1) hc1
      have : 0 < v 0 * (u 1 aStar - u 1 (Function.update aStar 1 (a 1))) := by
        apply mul_pos <;> linarith
      nlinarith
    · have := hNE 0 (a 0) hc0
      have : 0 < v 1 * (u 0 aStar - u 0 (Function.update aStar 0 (a 0))) := by
        apply mul_pos <;> linarith
      nlinarith
  ext μ
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hprob, hμ⟩
    obtain ⟨hi0, hb0⟩ := hμ 0
    obtain ⟨hi1, hb1⟩ := hμ 1
    obtain ⟨hf0, hl0⟩ := hb0 (aStar 0)
    obtain ⟨hf1, hl1⟩ := hb1 (aStar 1)
    have hXi : Integrable X μ :=
      ((hf0.sub hi0).const_mul (v 1)).add ((hf1.sub hi1).const_mul (v 0))
    have hXint : ∫ a, X a ∂μ = v 1 * (∫ a, u 0 (Function.update a 0 (aStar 0)) ∂μ - ∫ a, u 0 a ∂μ) +
        v 0 * (∫ a, u 1 (Function.update a 1 (aStar 1)) ∂μ - ∫ a, u 1 a ∂μ) := by
      have i1 : Integrable (fun a => v 1 * (u 0 (Function.update a 0 (aStar 0)) - u 0 a)) μ :=
        (hf0.sub hi0).const_mul (v 1)
      have i2 : Integrable (fun a => v 0 * (u 1 (Function.update a 1 (aStar 1)) - u 1 a)) μ :=
        (hf1.sub hi1).const_mul (v 0)
      have j1 : Integrable (fun a => u 0 a) μ := hi0
      have j2 : Integrable (fun a => u 1 a) μ := hi1
      calc ∫ a, X a ∂μ = ∫ a, v 1 * (u 0 (Function.update a 0 (aStar 0)) - u 0 a) ∂μ +
            ∫ a, v 0 * (u 1 (Function.update a 1 (aStar 1)) - u 1 a) ∂μ := integral_add i1 i2
        _ = _ := by
          rw [integral_const_mul, integral_const_mul, integral_sub hf0 j1, integral_sub hf1 j2]
    have hXle : ∫ a, X a ∂μ ≤ 0 := by
      rw [hXint]
      have := hv 0; have := hv 1
      nlinarith
    have hX0 : X =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun a => hXnn a) hXi).1
        (le_antisymm hXle (integral_nonneg hXnn))
    have hae : ∀ᵐ a ∂μ, a ∈ ({aStar} : Set (Fin 2 → Effort)) := by
      filter_upwards [hX0] with a ha
      by_contra hne
      exact (hXpos a hne).ne' ha
    have h1 : μ.restrict {aStar} = μ := Measure.restrict_eq_self_of_ae_mem hae
    have h2 : μ {aStar} = 1 := by
      rw [← prob_compl_eq_zero_iff (measurableSet_singleton _)]
      rw [ae_iff] at hae
      simpa [Set.compl_def] using hae
    rw [← h1, Measure.restrict_singleton, h2, one_smul]
  · rintro rfl
    refine ⟨inferInstance, fun i => ⟨integrable_dirac enorm_lt_top, fun b =>
      ⟨integrable_dirac enorm_lt_top, ?_⟩⟩⟩
    rw [integral_dirac, integral_dirac]
    exact hle i b
