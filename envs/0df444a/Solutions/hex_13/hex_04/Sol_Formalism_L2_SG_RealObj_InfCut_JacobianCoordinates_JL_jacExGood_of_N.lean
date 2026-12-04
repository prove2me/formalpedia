-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.jacExGood_of_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:49:38.174165+00:00
-- url     : https://prove2.me/submissions/85d77337-1ba6-40a8-a0c0-954b950c9505

import Mathlib
import Definitions.hex_60.hex_7d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacLocOfHpk
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
theorem _root_.solution (H : JacExGoodN) : JacExGood := by
  intro n r k ε e z z' T T' sc hF hG hsc
  have hn : n = 2 * r + k + 1 := by have := hF.dim; omega
  subst hn
  exact H r k ε e z z' T T' sc hF hG hsc
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
