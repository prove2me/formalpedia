-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.ct_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:32:05.886115+00:00
-- url     : https://prove2.me/submissions/50f1f1f3-3f04-4990-965e-80f965211f52

import Definitions.hex_8d.hex_b6.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AdelicInclusionThirdIdempotent
import Definitions.hex_1e.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvgEqOfIsAv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_d2.hex_94.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_IsAvLeft
import Theorems.hex_79.hex_21.Thm_PositivityTheory_ThKEnd_Cusp_isAv_left
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_ae.hex_f7.Thm_PositivityTheory_ThKEnd_Two_Semi_lat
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
open GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic
variable (C : Ctx σ W) (h : Fr (σ : E →+* E) W.J u u') {ct : (UA σ W.J → ℂ) → UA σ W.J → ℂ} (H : IsCt (colSp u) ct)
  {f : UA σ W.J → ℂ} (hf : IsAut (W := W) f)
include C h H hf
omit h
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution {n : UA σ W.J} (hn : n ∈ unipU σ W (colSp u)) (x) : ct f (n * x) = ct f x := by
  have := (C.good (colSp u)).lc
  have := (C.good (colSp u)).sc
  exact isAv_left (ι := Subgroup.subtype _) (C.lat _) (H.av f hf) ⟨n, hn⟩ x
end PositivityTheory.ThKEnd.Cusp
