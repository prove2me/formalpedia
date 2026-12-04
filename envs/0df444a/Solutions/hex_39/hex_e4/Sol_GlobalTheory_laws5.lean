-- Prove2me | solution 1 for GlobalTheory.laws5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:39:38.622005+00:00
-- url     : https://prove2.me/submissions/124b7b05-d8a2-4ee3-b80d-1edcca094d7e

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_bb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_b0.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsLinearOfIsPullUniformisation
import Definitions.hex_4e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkBaseChange
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_88.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws5
import Theorems.hex_ce.hex_b7.Thm_GlobalTheory_PullLinear_oLinear_of_isPullUnif
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_exists_oAct_of_isPullDeg
import Theorems.hex_3d.hex_51.Thm_GlobalTheory_psiOnExists
import Theorems.hex_ba.hex_67.Thm_GlobalTheory_qkToAk_baseChange
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_traceFormTwistIso_of_overPullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution (hG : _root_.ReciprocityTheory.ChartRestriction.G.Out.GlobalFnsSt) (hS : _root_.ReciprocityTheory.ChartRestriction.G.Out.SecBaseChangeSt) : _root_.ReciprocityTheory.ChartRestriction.G.Out.Laws5 := by
  refine ⟨?_, _root_.GlobalTheory.qkToAk_baseChange hG hS, _root_.GlobalTheory.psiOnExists⟩
  unfold _root_.ReciprocityTheory.ChartRestriction.G.Out.OLinBaseChangeSt
  intro R R' _ _ _ _ I I' hI hI' φ D A G _ _ U G' _ _ bc hbc A' D' hD U' hU O _ _ _ ιD ιA ιG
    hlin ιG' hG' ιA' hA'
  obtain ⟨x, ιD', h1, h2⟩ :=
    _root_.GlobalTheory.exists_oAct_of_isPullDeg hG R R' φ D.toPre D'.toPre hD O ιD
  letI := x
  refine ⟨x, ιD', h1, h2, ?_, ?_⟩
  · apply _root_.GlobalTheory.PullLinear.oLinear_of_isPullUnif R R' I I' φ D D' hD A A' G G' bc hbc U U' hU O
      ιD ιD' ιA ιA' ιG ιG'
    all_goals assumption
  · exact _root_.GlobalTheory.traceFormTwistIso_of_overPullback R R' φ D.toPre D'.toPre hD O ιD ιD' h1 h2
end _root_.GlobalTheory
end GlobalTheory
