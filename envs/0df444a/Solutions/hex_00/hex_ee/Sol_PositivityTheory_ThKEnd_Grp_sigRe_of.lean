-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.sigRe_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:44:19.058961+00:00
-- url     : https://prove2.me/submissions/d44b7a5f-e7ee-4521-907f-3840ad7f228d

import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_24.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_SigReOf
import Theorems.hex_d2.hex_63.Thm_P2M_PositivityTheory_ThKG_pairV__640b72633b7a
import Theorems.hex_04.hex_34.Thm_PositivityTheory_ThKEnd_Grp_I_both
import Theorems.hex_d8.hex_56.Thm_PositivityTheory_ThKEnd_Grp_move
import Theorems.hex_18.hex_12.Thm_PositivityTheory_ThKEnd_Grp_so_re
import Theorems.hex_81.hex_d8.Thm_PositivityTheory_ThKG_pairV
import Theorems.hex_eb.hex_30.Thm_PositivityTheory_ThKG_polData_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG PositivityTheory.ThKF
variable {n d : ℕ} {X X₂ : Spc F E n} {W W₂ : Spc F E d} {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
theorem solution (hA : ArchOp) (hM : CartanMove) (hC : CartanConj) (hI : PositivityTheory.ThKEst.IInv) (hS : PositivityTheory.ThKCT.SoStab) : SigRe := by
  intro F E _ _ _ _ _ σ B a a' G X om om' t V V' W t₂
  obtain ⟨h, hh, hθ⟩ := hC F E σ B _ G.W W _ _ t.base t.geo.hW t₂.geo.hW
  obtain ⟨g, hg⟩ := move (X₂ := V) hA hM (pairV t) (pairV t₂) hh hθ
  obtain ⟨g', hg'⟩ := move (X₂ := V') hA hM (pairV' t) (pairV' t₂) hh hθ
  refine ⟨h⁻¹, ?_⟩
  rintro _ ⟨Φ, hΦ, Φ', hΦ', rfl⟩
  refine ⟨_, hg Φ hΦ, _, ⟨hg' Φ' hΦ'.1, so_re (hS F E σ B _ _ _ _ _ _ _ _ _ _ _ _ (pairV' t) _ _ hΦ'.2)⟩, ?_⟩
  change _ = G.M.I om (om (g, h⁻¹) Φ) - G.M'.I om' (om' (g', h⁻¹) Φ')
  rw [I_both hI (pairV t) (polData_le t.geo.hM hΦ), I_both hI (pairV' t) (polData_le t.geo.hM' hΦ'.1)]
  rfl
