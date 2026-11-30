-- Prove2me | Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:54:31.275066+00:00
-- url     : https://prove2.me/theorems/7ff1e211-e553-4c0f-bdef-465117efa9da
-- title:
--   Exponential Gamma Integral Formula
-- statement:
--   Definitions and structural lemmas for Exponential Gamma Integral Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
namespace GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
def gen (P S R : Finset (SV k)) : ↥(P \ S) ⊕ ↥(S \ R) → A0 k := Sum.elim (fun u => wt S u) (fun u => rt S u)
def wall (P S R : Finset (SV k)) : ↥(P \ S) ⊕ ↥(S \ R) → A0 k := Sum.elim (fun u => rt P u) (fun u => wt R u)
variable {P S R : Finset (SV k)}
end GlobalTheory.Chamber.DampedCone
end


