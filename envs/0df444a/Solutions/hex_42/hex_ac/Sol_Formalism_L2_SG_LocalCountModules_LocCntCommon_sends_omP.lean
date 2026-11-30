-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.sends_omP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:20:46.578144+00:00
-- url     : https://prove2.me/submissions/bd5e5a2a-c567-44c6-8f42-f9a0eecae9c6

import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
import Definitions.hex_1a.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_GraphTransport
import Theorems.hex_6d.hex_00.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_smul_transport
import Theorems.hex_f1.hex_b6.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_om__mem_d7c7ecb5d1bb
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution {f₁ f₁' f₂ f₂' : Fin (r + 1) → V} (φ : H.Wb f₁ ≃ₗ[E] H.Wb f₂)
    (hD₁ : IsUnit (H.Dl f₁ f₁' (r + 1))) (hD₂ : IsUnit (H.Dl f₂ f₂' (r + 1)))
    (hs : H.SendsTo φ.toLinearMap (H.Dl f₂ f₂' (r + 1)) (H.Dl f₁ f₁' (r + 1)) (H.om' f₁ f₁')
      (H.om' f₂ f₂')) :
    φ (H.mkW f₁ ⟨omP H f₁ f₁', omP_mem H f₁ f₁' hD₁⟩) = H.mkW f₂ ⟨omP H f₂ f₂', omP_mem H f₂ f₂' hD₂⟩ := by
  have e := hs ⟨_, om'_mem H f₁ f₁'⟩ ⟨_, om'_mem H f₂ f₂'⟩ rfl rfl
  have e1 : H.mkW f₁ ⟨omP H f₁ f₁', omP_mem H f₁ f₁' hD₁⟩ =
      Ring.inverse (H.Dl f₁ f₁' (r + 1)) • H.mkW f₁ ⟨_, om'_mem H f₁ f₁'⟩ := by
    rw [← LinearMap.map_smul]
    rfl
  have e2 : H.mkW f₂ ⟨omP H f₂ f₂', omP_mem H f₂ f₂' hD₂⟩ =
      Ring.inverse (H.Dl f₂ f₂' (r + 1)) • H.mkW f₂ ⟨_, om'_mem H f₂ f₂'⟩ := by
    rw [← LinearMap.map_smul]
    rfl
  rw [e1, e2]
  exact smul_transport φ _ _ _ _ (Ring.inverse_mul_cancel _ hD₁) (Ring.inverse_mul_cancel _ hD₂) _ _ e
end Formalism.L2.SG.LocalCountModules.LocCntCommon
