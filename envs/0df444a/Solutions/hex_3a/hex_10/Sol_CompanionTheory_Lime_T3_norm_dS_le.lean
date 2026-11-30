-- Prove2me | solution 1 for CompanionTheory.Lime.T3.norm_dS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:53:00.848156+00:00
-- url     : https://prove2.me/submissions/b44bc5f2-fbf0-49c3-ac48-b1e900074819

import Definitions.hex_88.hex_9e.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_IntegrableOfDec
import Definitions.hex_4e.hex_ca.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HasDerivAtCurve
import Theorems.hex_03.hex_d4.Thm_CompanionTheory_Lime_T3_actM_smul
import Theorems.hex_38.hex_bc.Thm_CompanionTheory_Lime_T3_scale_le
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
import Theorems.hex_b2.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_smul
import Theorems.hex_e0.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_actM_smul
import Theorems.hex_34.hex_c6.Thm_ReciprocityTheory_ChartRestriction_DS_dS_eq_actM
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_ca.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_mem_smD_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM dS IsSmoothVecU mem_smD_iff isDerivedOn_smE dS_eq_actM)
variable {m : ℕ} {ε : Fin m → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)}
namespace CompanionTheory.Lime.T3
theorem _root_.solution (x : smD ε π) {C : ℝ} (hC : ∀ X, hs X ≤ 1 → ‖actM (smE ε π) X x‖ ≤ C)
    (Y : Matrix (Fin m) (Fin m) ℂ) : ‖actM (smE ε π) Y x‖ ≤ Real.sqrt (hs Y) * C :=
  scale_le (fun X => actM (smE ε π) X x) (actM_smul x) hC Y
end CompanionTheory.Lime.T3
