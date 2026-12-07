-- Prove2me | solution 1 for GlobalTheory.CoreOrth.residue_zeros
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:10.430729+00:00
-- url     : https://prove2.me/submissions/a0c97085-3b65-4b2d-98ba-9671bbb7a87f

import Mathlib
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_9c.hex_08.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MooreNorm
import Definitions.hex_b1.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusPolydiscWindowsSurjectiveBoundsZeroStatement
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftHasSumZeroOfSurjectiveModPrimeStatement
import Definitions.hex_20.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltFrobeniusLaurentSeriesHasSumBoundFrobenius
import Definitions.hex_0c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltToComplexPAdicBasicLaws
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_1b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltMultiplicativeExtensionSurjectiveStatement
import Definitions.hex_ac.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltOrthOfUntiltOrthStatement
import Definitions.hex_7c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltedSeriesRowSubUntiltTruncatedAdditiveRowStatement
import Definitions.hex_1d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumMulUntiltFrobeniusDoubleSeriesEqZeroStatement
import Definitions.hex_57.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltComplexPadicIsAlgClosedUnitBallStatement
import Definitions.hex_98.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrthogonalFamilyResidueZeros
import Theorems.hex_20.hex_d3.Thm_GlobalTheory_CoreOrth_core
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_a5.Thm_GlobalTheory_T_tilt_complexPadic_isAlgClosed_unitBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CoreOrth
namespace GlobalTheory.CoreOrth
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (h : ℕ) (μ : Fin h → ℂ_[l]), 2 ≤ h → (∀ i, μ i ≠ 0 ∧ ‖μ i‖ ≤ 1) → Antitone (fun i => ‖μ i‖) → (∀ i j, ‖μ i‖ < l * ‖μ j‖) → (∀ (c : Fin h → ℚ_[l]) (j : Fin h), ‖c j‖ * ‖μ j‖ ≤ ‖∑ i, algebraMap ℚ_[l] ℂ_[l] (c i) * μ i‖) → ∃ (y : Fin h → ℕ → Formalism.Per.Fl l) (j0 : Fin h) (r R : ℝ), 0 ≤ r ∧ r < 1 ∧ R < 1 ∧ (∀ a k, ‖sh (y a k)‖ ≤ R) ∧ (∀ k, ‖sh (y j0 k)‖ ≤ r) ∧ r ^ l ^ h < ‖sh (y j0 0)‖ ∧ ∀ i : Fin h, ∑ j, μ j * abelian₂ h i (y j) = 0 := by
  intro l _ h μ h2 hμ hanti hratio horth
  obtain ⟨hac, ι, hs, hon⟩ := GlobalTheory.T.tilt_complexPadic_isAlgClosed_unitBall l
  haveI := hac
  exact core l (Tilt ℂ_[l] NormedField.valuation (GroundTheory.PAdicHodge.normInteger ℂ_[l]) GroundTheory.PAdicHodge.normInteger_integers l) ι (GroundTheory.PAdicHodge.tiltSharp ℂ_[l] l) (fun z => GroundTheory.PAdicHodge.norm_tiltSharp z) hs hon
    h μ h2 hμ hanti hratio horth
end GlobalTheory.CoreOrth
