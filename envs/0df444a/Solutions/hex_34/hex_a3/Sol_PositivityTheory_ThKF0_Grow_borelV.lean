-- Prove2me | solution 1 for PositivityTheory.ThKF0.Grow.borelV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:36:35.716125+00:00
-- url     : https://prove2.me/submissions/06dca238-eb98-4e3f-a996-2b62cdb2ebc8

import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_2c.hex_1a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ContinuousOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKF0.Grow
theorem _root_.solution : BorelSpace (V F κ) := by
  have : BorelSpace (mixedEmbedding.mixedSpace F) := inferInstance
  exact Pi.borelSpace
end PositivityTheory.ThKF0.Grow
