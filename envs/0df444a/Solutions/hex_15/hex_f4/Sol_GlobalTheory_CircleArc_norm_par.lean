-- Prove2me | solution 1 for GlobalTheory.CircleArc.norm_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:29:06.291177+00:00
-- url     : https://prove2.me/submissions/dfb11c5e-c003-4733-8e68-8dab93865013

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_d3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal
noncomputable section
open GlobalTheory GlobalTheory.CircleArc
attribute [local instance] GlobalTheory.CircleArc.factTwoPiPos
namespace GlobalTheory.CircleArc
theorem _root_.solution (x) : ‖par x‖ = 1 := Circle.norm_coe _
end GlobalTheory.CircleArc
