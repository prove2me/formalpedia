-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.admissible_B7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:04:06.251837+00:00
-- url     : https://prove2.me/submissions/d6a065f6-d405-4813-98a0-73e94d6031b4

import Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
import Definitions.hex_12.hex_a2.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_ClosureSecondPart
import Definitions.hex_12.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleB7
import Theorems.hex_e2.hex_74.Thm_Formalism_InvariantFactorPaths_ColumnFamilies_Top_closure_second_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.TensorColumnFamily D := by
  intro n _ M M' b hM
  obtain ⟨h1, h2, h3⟩ := Formalism.InvariantFactorPaths.ColumnFamilies.Top.closure_second_part n (br_toC M) (br_toC M') b (hM.map br_cfToC)
  exact ⟨fun e he => (h1 e he).map br_cfOfC, fun e he => (h2 e he).map br_cfOfC, fun e he => (h3 e he).map br_cfOfC⟩
end Formalism.MainNotions.G.ColumnFamilies
