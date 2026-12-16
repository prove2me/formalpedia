-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_heisenberg_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:18.352633+00:00
-- url     : https://prove2.me/submissions/08b7aeb0-25ab-42c9-a1a8-6e59ca641e3b

import Mathlib
import Definitions.hex_30.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeisenbergSchwartz
import Definitions.hex_cf.hex_52.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_HeisSch
import Definitions.hex_89.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeisenbergSchwartzStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_5a.hex_19.Thm_GlobalTheory_CompanionTheory_HeisSchwartz_heisSch_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.GramSchwartzFunctions.EC.HeisSch := by
  first | exact @GlobalTheory.CompanionTheory.HeisSchwartz.heisSch_holds | exact GlobalTheory.CompanionTheory.HeisSchwartz.heisSch_holds | (intros; apply GlobalTheory.CompanionTheory.HeisSchwartz.heisSch_holds <;> assumption)
end _root_.GlobalTheory.T
