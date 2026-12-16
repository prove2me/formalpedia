-- Prove2me | Definitions.hex_38.hex_12.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityConjugation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:55:58.48378+00:00
-- url     : https://prove2.me/theorems/3812db60-a37f-541e-b49b-e8238fa51ff5
-- title:
--   Heat and heat-gradient operators in a moving frame
-- statement:
--   Let $S(t)$ and $S^{\nabla}(t)$ denote the whole-line Cauchy heat and heat-gradient operators. For real $c,t,x$ and a real-valued spatial function $f$ on $\mathbb R$, define
--   $$
--   (S_c(t)f)(x)=(S(t)f)(x+ct),\qquad (S_c^{\nabla}(t)f)(x)=(S^{\nabla}(t)f)(x+ct).
--   $$
--
--   These operators express the heat and heat-gradient contributions in coordinates moving at speed $c$ by translating their output profiles.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityConjugation.lean, lines 22-28, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_35.hex_f0.Def_Chemotaxis_Paper1_WholeLineCauchyDuhamel
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The moving-frame version of the canonical Cauchy heat operator. -/
def movingFrameHeatOp (c t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wholeLineCauchyHeatOp t f (x + c * t)
/-- The moving-frame version of the canonical Cauchy heat-gradient operator. -/
def movingFrameHeatGradOp (c t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  wholeLineCauchyHeatGradOp t f (x + c * t)
end Chemotaxis.Paper1
end
end


