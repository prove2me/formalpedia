-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.algGAllT_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:32:20.793365+00:00
-- url     : https://prove2.me/submissions/fd342deb-5553-4a51-87be-63b3b96aff1b

import Definitions.hex_9e.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_CardThetaGCScale
import Definitions.hex_eb.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondProjConjAlgebra
import Definitions.hex_69.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleFinal
import Theorems.hex_6b.hex_4b.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_det_dlast
import Theorems.hex_6c.hex_08.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_head_dlast
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_algGAllNS_holds
import Theorems.hex_ea.hex_08.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_scaleChoice_holds
import Theorems.hex_1a.hex_ac.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_card_thetaGC_scale
import Theorems.hex_3e.hex_b6.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mem_O_of_comp
import Theorems.hex_09.hex_56.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_q_ne
import Theorems.hex_03.hex_4f.Thm_Formalism_MainNotions_LocalModelPeriodLattices_cj_mem_O


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution : AlgGAllT := by
  intro F _ _ _ E _ _ _ _ M g hs r T T' hT hq Zh₁ Zh₂ Z₁ Z₂ e₁ e₂ u₁ u₂ hrel hG₁ hG₂ hT0
  obtain ⟨α, hα, hαO, hβO, Z₁', Z₂', e₁', e₂', d₁, d₂, s₁, s₂, hcard⟩ :=
    Formalism.L2.SG.LocalCountModules.AlgGSplit.scaleChoice_holds F E M g hs r T T' hT hq hT0 Zh₁ Zh₂ Z₁ Z₂ e₁ e₂ u₁ u₂ hrel
  have hαu : IsUnit α := ⟨⟨α, M.L.cj α, hα, by rw [mul_comm]; exact hα⟩, rfl⟩
  have hcj : ∀ x : E, (M.L.cj : E →+* E) ((M.L.cj : E →+* E) x) = x := M.L.cj_cj
  have hH : ScHyp M.L.O (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) (algebraMap F E T) (algebraMap F E T') α :=
    { cjcj := hcj
      cjO := fun x hx => cj_mem_O M.L hx
      qic := AlgEquiv.commutes _ _
      Tc := AlgEquiv.commutes _ _
      T'c := AlgEquiv.commutes _ _
      αO := hαO
      αn := hα
      βO := hβO }
  have hqq : algebraMap F E (g.q : F) * algebraMap F E ((g.q : F)⁻¹) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (q_ne g), map_one]
  have hqO : algebraMap F E (g.q : F) ∈ M.L.O :=
    mem_O_of_comp g _ (by rw [AlgEquiv.commutes]; exact g.q.2) (by rw [AlgEquiv.commutes]; exact g.q.2)
  have hdet : ∀ Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E, (Zh * dlast r α).det = Zh.det * α := fun Zh => by
    rw [Matrix.det_mul, det_dlast]
  have hN : ∀ Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E,
      (Zh * dlast r α).det * M.L.cj (Zh * dlast r α).det = Zh.det * M.L.cj Zh.det := fun Zh => by
    rw [hdet, map_mul]; linear_combination (Zh.det * M.L.cj Zh.det) * hα
  have key := Formalism.L2.SG.LocalCountModules.AlgGSplit.algGAllNS_holds F E M g hs r T T' hT hq (Zh₁ * dlast r α) (Zh₂ * dlast r α) Z₁' Z₂'
    e₁' e₂' (by rw [hdet]; exact u₁.mul hαu) (by rw [hdet]; exact u₂.mul hαu)
    (by rw [hdet, hdet, head_dlast, head_dlast]; linear_combination α * hrel)
    (by rw [hN, head_dlast]; exact hG₁) (by rw [hN, head_dlast]; exact hG₂) hT0 d₁ d₂ s₁ s₂
  rw [card_thetaGC_scale _ hH hqq hqO, hcard] at key
  exact key
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
