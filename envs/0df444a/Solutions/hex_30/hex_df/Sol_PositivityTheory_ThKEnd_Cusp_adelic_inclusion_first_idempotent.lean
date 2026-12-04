-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.adelic_inclusion_first_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:11:56.696602+00:00
-- url     : https://prove2.me/submissions/4173e180-c2d4-4680-be5c-ad9441874309

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_03.hex_5c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_FirstIdempotentAdjointThird
import Definitions.hex_d4.hex_ca.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_StageB
import Definitions.hex_2d.hex_b4.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_ContinuousExpG
import Definitions.hex_8d.hex_b6.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AdelicInclusionThirdIdempotent
import Theorems.hex_55.hex_4f.Thm_PositivityTheory_ThKEnd_Cusp_incM_row
import Theorems.hex_80.hex_e9.Thm_PositivityTheory_ThKEnd_Grp_incM_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEnd.Grp PositivityTheory.ThKEnd.Two
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d j : ℕ}
  {W : Spc F E d} {u u' : Matrix (Fin d) (Fin j) E}
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution : incM F (e1 (σ : E →+* E) W.J u u') = e1 (cR σ) (incM F W.J) (incM F u) (incM F u') := by
  rw [e1, e1, incM_mul, incM_row]
end PositivityTheory.ThKEnd.Cusp
