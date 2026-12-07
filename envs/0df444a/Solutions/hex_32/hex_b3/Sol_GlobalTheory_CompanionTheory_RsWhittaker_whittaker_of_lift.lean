-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RsWhittaker.whittaker_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:31.118829+00:00
-- url     : https://prove2.me/submissions/53c7e024-e0d8-4c45-aed9-48e4750feea3

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_43.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftWhittakerExpansion
import Theorems.hex_40.hex_d0.Thm_GlobalTheory_CompanionTheory_RsWhittaker_wh_central
import Theorems.hex_ca.hex_b2.Thm_GlobalTheory_CompanionTheory_RsWhittaker_wh_law
import Theorems.hex_26.hex_78.Thm_GlobalTheory_CompanionTheory_RsWhittaker_wh_continuous
import Theorems.hex_08.hex_46.Thm_GlobalTheory_CompanionTheory_RsWhittaker_whittaker_value

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RsWhittaker
open Ad3 Ad3.R
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GlobalTheory.CompanionTheory.RsWhittaker
theorem _root_.solution : Ad3.R.F2 := by
  intro k N _ _ χ _ f a hf ha ω φ _ hl
  exact ⟨wh_continuous hl.cont, fun x g => wh_law hl.left x g, fun z g => wh_central hl.cen z g,
    fun t => whittaker_value hf.exp ha.2.1 hl t⟩
end GlobalTheory.CompanionTheory.RsWhittaker
