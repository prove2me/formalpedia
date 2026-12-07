-- Prove2me | solution 1 for GlobalTheory.T.topologicalKrullDim_generic_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:06:21.783096+00:00
-- url     : https://prove2.me/submissions/b441c648-2794-4d4c-adb3-0f0c47e68768

import Mathlib
import Definitions.hex_76.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpen
import Mathlib
import Definitions.hex_25.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartTrdegEqRelDim
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimGenericOpenStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_54.hex_56.Thm_GlobalTheory_Vert_Model_topologicalKrullDim_open_of_le_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (M : GlobalTheory.Vert.Model O) (V : M.X.Opens), V ≤ M.gen → (V : Set M.X).Nonempty → topologicalKrullDim (V : Set M.X) = M.relDim := by
  first | exact @GlobalTheory.Vert.Model.topologicalKrullDim_open_of_le_gen | exact GlobalTheory.Vert.Model.topologicalKrullDim_open_of_le_gen | (intros; apply GlobalTheory.Vert.Model.topologicalKrullDim_open_of_le_gen <;> assumption)
end _root_.GlobalTheory.T
