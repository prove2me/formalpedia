-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatPtsUnn.ratPtsUnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:53:47.326971+00:00
-- url     : https://prove2.me/submissions/6d0931a3-9265-4bb4-a90e-2d70f8e333f6

import Mathlib
import Definitions.hex_46.hex_da.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_WeilSiegelTheta_EisCellsDefs
import Definitions.hex_f3.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinRationalPoints
import Theorems.hex_db.hex_73.Thm_GlobalTheory_CompanionTheory_RatPtsUnn_clause1
import Theorems.hex_81.hex_ac.Thm_GlobalTheory_CompanionTheory_RatPtsUnn_clause2
import Theorems.hex_86.hex_3a.Thm_GlobalTheory_CompanionTheory_RatPtsUnn_clause3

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatPtsUnn
variable {D : D7} {n : ℕ}
namespace GlobalTheory.CompanionTheory.RatPtsUnn
theorem _root_.solution : RatPts := fun _ _ => ⟨clause1, clause2, clause3⟩
end GlobalTheory.CompanionTheory.RatPtsUnn
