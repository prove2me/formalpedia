-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CoeffWord.abs_le_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:37:04.191195+00:00
-- url     : https://prove2.me/submissions/c90164b0-046e-4802-9987-9c0cd2b83c0d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_35.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionVerticalPerturbationBoundStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_d7.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogNormIntegralVerticalInvarianceStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ee.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependence
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
namespace GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
theorem _root_.solution {Λ : Type*} {m : ℕ} (T : Λ → Λ) (H : Λ) (Good : Λ → Prop) (G : (Fin m → Λ) → ℝ)
    (hadd : ∀ (L : Fin m → Λ) (i : Fin m) (C : Λ), (∀ j, Good (L j)) → Good C →
      G (Function.update L i (T C)) = G (Function.update L i C) + G (Function.update L i H))
    (hT : ∀ C, Good C → Good (T C)) (hH : Good H) (E : Fin m → Λ) (hE : ∀ i, Good (E i)) (M : ℝ)
    (hM : ∀ L : Fin m → Λ, (∀ i, L i = H ∨ L i = T (E i)) → |G L| ≤ M) :
    |G E| ≤ 2 ^ m * M := by
  classical
  have key : ∀ s : Finset (Fin m), ∀ L : Fin m → Λ, (∀ i ∈ s, L i = E i) →
      (∀ i, i ∉ s → L i = H ∨ L i = T (E i)) → |G L| ≤ 2 ^ s.card * M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro L _ h
      simpa using hM L fun i => h i (by simp)
    | insert i s hi ih =>
      intro L h1 h2
      have hLi : L i = E i := h1 i (Finset.mem_insert_self _ _)
      have hgood : ∀ j, Good (L j) := by
        intro j
        by_cases hj : j ∈ insert i s
        · rw [h1 j hj]; exact hE j
        · rcases h2 j hj with h | h
          · rw [h]; exact hH
          · rw [h]; exact hT _ (hE j)
      have hs := hadd L i (E i) hgood (hE i)
      have hself : Function.update L i (E i) = L := by
        rw [← hLi]; exact Function.update_eq_self i L
      rw [hself] at hs
      have b : ∀ Y, (Y = H ∨ Y = T (E i)) → |G (Function.update L i Y)| ≤ 2 ^ s.card * M := by
        intro Y hY
        refine ih _ (fun j hj => ?_) (fun j hj => ?_)
        · have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [Function.update_of_ne hji]
          exact h1 j (Finset.mem_insert_of_mem hj)
        · by_cases hji : j = i
          · subst hji
            simpa using hY
          · rw [Function.update_of_ne hji]
            exact h2 j (by simp [hji, hj])
      obtain ⟨a1, a2⟩ := abs_le.1 (b _ (Or.inr rfl))
      obtain ⟨c1, c2⟩ := abs_le.1 (b _ (Or.inl rfl))
      have e : (2 : ℝ) ^ (insert i s).card * M = 2 * (2 ^ s.card * M) := by
        rw [Finset.card_insert_of_notMem hi, pow_succ]; ring
      rw [e]
      exact abs_le.2 ⟨by linarith, by linarith⟩
  simpa using key Finset.univ E (fun i _ => rfl) (fun i hi => absurd (Finset.mem_univ i) hi)
end GlobalTheory.CompanionTheory.Ar.PB.CoeffWord
