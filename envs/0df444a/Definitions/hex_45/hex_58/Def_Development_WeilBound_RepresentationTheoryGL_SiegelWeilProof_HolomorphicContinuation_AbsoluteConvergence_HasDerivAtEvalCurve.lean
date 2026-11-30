-- Prove2me | Definitions.hex_45.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtEvalCurve
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtEvalCurve
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T03:17:15.75188+00:00
-- url     : https://prove2.me/theorems/45588343-099e-57d7-bfe5-7c92d104190c
-- title:
--   Has Deriv At Eval Curve
-- statement:
--   Definitions and structural lemmas for Has Deriv At Eval Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/HasDerivAtEvalCurve.lean

import Mathlib
import Definitions.hex_49.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousEvX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
namespace PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
def scal (α : Fin n → ℝ) (x : Fin m → Fin n → ℂ) : Fin m → Fin n → ℂ := fun a j => (α j : ℂ) * x a j
def aH (X : Fin n → ℝ) (h : ℝ) : Fin n → ℝ := fun j => Real.exp (h * X j)
end PositivityTheory.Rg.Sw.AbsSt.DF


