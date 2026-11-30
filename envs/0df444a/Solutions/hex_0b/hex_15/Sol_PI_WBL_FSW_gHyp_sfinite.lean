-- Prove2me | solution 1 for PI.WBL.FSW.gHyp_sfinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:19:48.914707+00:00
-- url     : https://prove2.me/submissions/5977931c-b275-43d8-b00d-86b1249633ba

import Definitions.hex_76.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSStatements
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Definitions.hex_da.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSWeil
import Theorems.hex_0a.hex_98.Thm_PI_WBL_FSW_sfinite_quot
import Theorems.hex_2e.hex_e0.Thm_PI_WBL_FSW_quot_map
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.FSW
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ}
namespace PI.WBL.FSW
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp]
    {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} {μW μN μG ν : Measure (Mt k r)}
    {σ : Mx k r → (H →L[ℂ] H)} (hG : GHyp z π μW μN μG ν σ) :
    SFinite μW ∧ SFinite μN ∧ SFinite ν ∧ μG = (ν.prod (μW.prod μN)).map psiMap := by
  obtain ⟨-, hGh, -, -, ⟨hWh, -⟩, ⟨κ, -, -, hκ⟩, hq⟩ := hG
  have : SigmaFinite μG := hGh.1
  have : SigmaFinite μW := hWh.1
  have : SFinite μN := by rw [hκ]; infer_instance
  have : SFinite (muSof μW μN) := by unfold muSof; infer_instance
  have : SFinite ν := sfinite_quot hGh.2.1 hq
  exact ⟨inferInstance, inferInstance, inferInstance, quot_map hq⟩
end PI.WBL.FSW
