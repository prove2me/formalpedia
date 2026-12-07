-- Prove2me | solution 2 for GlobalTheory.T.splitPlace_thetaLattice_halves_selfDual_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:23:54.588333+00:00
-- url     : https://prove2.me/submissions/c9614883-20eb-4472-a06e-f88b9aafe4db

import Mathlib
import Definitions.hex_1d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceThetaLatticeHalvesSelfDualFrames
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_07.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceThetaLatticeHalvesSelfDualFramesStatement
import Theorems.hex_55.hex_51.Thm_GlobalTheory_SplitLatticeHalves_splitLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, SplitLattice D := by
  first | exact @GlobalTheory.SplitLatticeHalves.splitLattice | exact GlobalTheory.SplitLatticeHalves.splitLattice | (intros; apply GlobalTheory.SplitLatticeHalves.splitLattice <;> assumption)
end _root_.GlobalTheory.T
