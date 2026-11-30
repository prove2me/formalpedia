-- Prove2me | solution 1 for CompanionTheory.Lime.T3.inner_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:49:13.287766+00:00
-- url     : https://prove2.me/submissions/480bc481-759b-4467-a14e-b90130031dc7

import Definitions.hex_4e.hex_ca.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HasDerivAtCurve
import Definitions.hex_bb.hex_e6.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OrbitDeriv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS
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
theorem _root_.solution (hπ : IsURepOn (UJset ε) π) (g k : UJ ε) (a b : H) :
    ⟪π (uMat g) a, π (uMat k) b⟫_ℂ = ⟪a, π (uMat (g⁻¹ * k)) b⟫_ℂ := by
  have mem : ∀ h : UJ ε, uMat h ∈ UJset ε := fun h => h.2
  have hk : uMat k = uMat g * uMat (g⁻¹ * k) := by
    have e : k = g * (g⁻¹ * k) := (mul_inv_cancel_left g k).symm
    conv_lhs => rw [e]
    rfl
  rw [hk, hπ.1.2 _ (mem g) _ (mem _), ContinuousLinearMap.comp_apply]
  let L : H →ₗᵢ[ℂ] H := { toLinearMap := (π (uMat g)).toLinearMap, norm_map' := hπ.2.1 _ (mem g) }
  exact L.inner_map_map a _
end CompanionTheory.Lime.T3
