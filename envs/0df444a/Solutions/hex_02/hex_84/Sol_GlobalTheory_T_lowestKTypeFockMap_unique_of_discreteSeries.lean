-- Prove2me | solution 1 for GlobalTheory.T.lowestKTypeFockMap_unique_of_discreteSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:34.767362+00:00
-- url     : https://prove2.me/submissions/5597f5e8-22a6-41be-9e2b-00e9c530f88e

import Mathlib
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSumWordCombinationCoefficientsLe
import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_a8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSumWordCombinationCoefficientsLeStatement
import Theorems.hex_24.hex_55.Thm_GlobalTheory_ArchRec_IoPhase_ioUniq_of_discreteSeriesCover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∀ D : D7, IoUniq D := by
  first | exact @GlobalTheory.ArchRec.IoPhase.ioUniq_of_discreteSeriesCover | exact GlobalTheory.ArchRec.IoPhase.ioUniq_of_discreteSeriesCover | (intros; apply GlobalTheory.ArchRec.IoPhase.ioUniq_of_discreteSeriesCover <;> assumption)
end _root_.GlobalTheory.T
