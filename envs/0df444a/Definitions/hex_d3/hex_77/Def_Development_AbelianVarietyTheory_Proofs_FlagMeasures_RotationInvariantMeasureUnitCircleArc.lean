-- Prove2me | Definitions.hex_d3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:16.202783+00:00
-- url     : https://prove2.me/theorems/d377167b-c7cd-5124-b009-d32618d05b3a
-- title:
--   Rotation Invariant Measure Unit Circle Arc
-- statement:
--   Definitions and structural lemmas for Rotation Invariant Measure Unit Circle Arc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArc.lean

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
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
namespace GlobalTheory.CircleArc
local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
def par (x : AddCircle (2 * Real.pi)) : ℂ := (AddCircle.toCircle x : Circle)
end GlobalTheory.CircleArc


