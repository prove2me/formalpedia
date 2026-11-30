-- Prove2me | Definitions.hex_47.hex_a0.Def_actuarial_bVariance
-- name    : actuarial_bVariance
-- status  : Definition
-- author  : @WillR
-- created : 2026-10-12T19:20:38.050614+00:00
-- url     : https://prove2.me/theorems/47a000ae-29d4-49be-961c-a32f7d56b6d6
-- title:
--   Variance calculated from pathwise moments
-- statement:
--   Variance calculated from pathwise moments.
--
--   Mathematical relation:
--
--   $$
--   \operatorname{Var}(Z)=\mathbb E[Z^2]-(\mathbb E[Z])^2
--   $$
--
--   Timing and admissibility conditions are the exact conditions of the declaration. Cash amounts are per instalment and present values are at valuation time zero.
-- source:
--   Original derived finite-cashflow result, contextual source page 143, Annual life annuities (Chapter 5, section 5.4). D. C. M. Dickson, M. R. Hardy and H. R. Waters (2020), Actuarial Mathematics for Life Contingent Risks, third edition, Cambridge University Press. https://www.cambridge.org/highereducation/books/actuarial-mathematics-for-life-contingent-risks/281DA4E8D523A6B23280ADC3D165AFDA/contents/4EB4E907782E2CD9CF0447D8F5DF1F6E. The cited page identifies the surrounding topic, not a numbered theorem with this exact Lean signature.

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_51.hex_42.Def_actuarial_bExpectedPV
import Definitions.hex_91.hex_b6.Def_actuarial_bSecondMoment

namespace ActuarialAnnuities

noncomputable def bVariance (h a n g delta : ℕ) (v : ℝ) (b p : ℕ → ℝ) : ℝ := bSecondMoment h a n g delta v b p - (bExpectedPV h a n g delta v b p)^2

end ActuarialAnnuities


