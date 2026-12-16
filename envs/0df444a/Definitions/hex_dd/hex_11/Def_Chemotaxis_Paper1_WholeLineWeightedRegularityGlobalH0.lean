-- Prove2me | Definitions.hex_dd.hex_11.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalH0
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityGlobalH0
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:27:21.285608+00:00
-- url     : https://prove2.me/theorems/dd115ef0-d5a1-5c4b-8a44-91be9e1cf164
-- title:
--   Phase-translated datum at a global restart index
-- statement:
--   For chemotaxis parameters and a bounded uniformly continuous initial profile $u_0$ on $\mathbb R$, let $d_n$ be the canonical global restart datum and let $h$ be the associated half-step length. At each $n\in\mathbb N$ and for speed $c\in\mathbb R$, the translated datum is defined by
--   $$
--   \tau_{cnh}d_n,
--   $$
--   where $\tau_\xi$ denotes spatial translation by phase $\xi$. The result is a bounded uniformly continuous whole-line profile.
--
--   This definition places the $n$th restart datum in the moving frame with the phase accumulated over the preceding $n$ half-steps.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGlobalH0.lean, lines 22-28, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_fa.hex_3d.Def_Chemotaxis_Paper1_WholeLineCauchyCanonicalSegments
import Definitions.hex_be.hex_3d.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityBUCTranslate
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The `n`-th canonical restart datum, translated by the wave phase already
accumulated during the preceding `n` half-steps. -/
def wholeLineCauchyGlobalTranslatedDatumIndex
    (p : CMParams) (u₀ : WholeLineBUC) (c : ℝ) (n : ℕ) : WholeLineBUC :=
  wholeLineBUCTranslate
    (c * ((n : ℝ) * wholeLineCauchyGlobalStep p u₀))
    (wholeLineCauchyGlobalDatum p u₀ n)
end Chemotaxis.Paper1
end
end


