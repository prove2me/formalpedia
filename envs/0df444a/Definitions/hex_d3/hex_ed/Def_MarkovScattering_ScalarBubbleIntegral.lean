-- Prove2me | Definitions.hex_d3.hex_ed.Def_MarkovScattering_ScalarBubbleIntegral
-- name    : MarkovScattering_ScalarBubbleIntegral
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:23:13.120801+00:00
-- url     : https://prove2.me/theorems/d3ed014b-6560-4ac0-b1d3-7499b518d5ae
-- title:
--   Zero-external-energy scalar Euclidean bubble
-- statement:
--   Defines a fixed positive-energy line factor Lₐ(k)=2a/(a²+k²) and the scalar two-line bubble as the product integral with measure dk/(2π).
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ScalarBubble.lean#L11-L32

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace MarkovScattering.ScalarBubble
noncomputable section
open MeasureTheory

def line (a k : ℝ) : ℝ := 2*a / (a^2+k^2)

def loopIntegral (a b : ℝ) : ℝ := (∫ k, line a k * line b k) / (2*Real.pi)

end
end MarkovScattering.ScalarBubble


