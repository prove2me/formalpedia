-- Prove2me | Definitions.hex_55.hex_b0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveWindowForcing
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityPositiveWindowForcing
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:21:10.317466+00:00
-- url     : https://prove2.me/theorems/55b0df6a-b822-51a0-812f-69b4184febbc
-- title:
--   Whole-line square-integrable realization on a closed time window
-- statement:
--   For real endpoints $a\le b$ and a scalar trajectory $g$ on $\mathbb R\times\mathbb R$, the bundle defines an $L^2(\mathbb R)$-valued trajectory by first projecting the time argument onto $[a,b]$ and then taking the total whole-line $L^2$ realization of that spatial slice. Denoting this realization by $\mathcal L_2$, the definition is
--   $$
--   G(s)=\mathcal L_2\bigl(g(\min\{b,\max\{a,s\}\},\cdot)\bigr),\qquad s\in\mathbb R.
--   $$
--
--   The definition supplies a forcing trajectory valued in $L^2(\mathbb R)$ for all real time arguments, with its dependence on time mediated by the projection onto the closed window.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityPositiveWindowForcing.lean, lines 21-25, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_62.hex_51.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTimeClosure
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical whole-line `L²` realization of a scalar trajectory after
clamping time to a closed window. -/
def wholeLineRealL2PositiveWindowTrajectory
    {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ → ℝ) (s : ℝ) : WholeLineRealL2 :=
  wholeLineRealL2Total (g (Set.projIcc a b hab s))
end Chemotaxis.Paper1
end
end


