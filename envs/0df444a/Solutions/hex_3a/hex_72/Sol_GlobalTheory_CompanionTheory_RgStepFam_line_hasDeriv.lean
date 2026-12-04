-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgStepFam.line_hasDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:04:50.66592+00:00
-- url     : https://prove2.me/submissions/9c4001ba-2c85-4c01-a89a-59365ddcc3da

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_b3.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_Curves
import Definitions.hex_b9.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FamilyInduction
import Theorems.hex_73.hex_66.Thm_GlobalTheory_CompanionTheory_RgStepFam_mul_inUJ
import Theorems.hex_e9.hex_94.Thm_Formalism_REAL_exp_indefinite_unitary_holds
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgStepFam
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.J ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {X : GMod n} {ι : Type} {c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)}
namespace GlobalTheory.CompanionTheory.RgStepFam
theorem _root_.solution (hc : IsCoefFam ε X c) (i : ι) (u : X.V) {Y g : Matrix (Fin n) (Fin n) ℂ}
    (hY : Formalism.REAL.inG ε Y) (hg : Formalism.REAL.inUJ ε g) (s : ℝ) :
    HasDerivAt (fun t : ℝ => c i u (g * NormedSpace.exp ((t : ℂ) • Y)))
      (c i (actM X.E Y u) (g * NormedSpace.exp ((s : ℂ) • Y))) s := by
  have hgs : Formalism.REAL.inUJ ε (g * NormedSpace.exp ((s : ℂ) • Y)) :=
    mul_inUJ hg (Formalism.REAL.exp_indefinite_unitary_holds n ε Y hY s)
  have h0 := hc.1 i u Y hY _ hgs
  have h0' : HasDerivAt (fun t : ℝ => c i u (g * NormedSpace.exp ((s : ℂ) • Y) * NormedSpace.exp ((t : ℂ) • Y)))
      (c i (actM X.E Y u) (g * NormedSpace.exp ((s : ℂ) • Y))) (s - s) := by
    rw [sub_self]
    exact h0
  have h1 : HasDerivAt (fun t : ℝ => c i u (g * NormedSpace.exp ((s : ℂ) • Y) * NormedSpace.exp (((t - s : ℝ) : ℂ) • Y)))
      (c i (actM X.E Y u) (g * NormedSpace.exp ((s : ℂ) • Y))) s :=
    HasDerivAt.comp_sub_const s s h0'
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show c i u (g * NormedSpace.exp ((t : ℂ) • Y)) =
    c i u (g * NormedSpace.exp ((s : ℂ) • Y) * NormedSpace.exp (((t - s : ℝ) : ℂ) • Y))
  rw [Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ (((Commute.refl Y).smul_left _).smul_right _), ← add_smul]
  push_cast
  ring_nf
end GlobalTheory.CompanionTheory.RgStepFam
