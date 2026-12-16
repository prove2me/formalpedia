-- Prove2me | Definitions.hex_fb.hex_44.Def_Chemotaxis_Paper1_WaveNegativePinnedSchauder
-- name    : Chemotaxis_Paper1_WaveNegativePinnedSchauder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:43:37.662952+00:00
-- url     : https://prove2.me/theorems/fb44d52a-7b90-5e6d-b5f0-23445362bba9
-- title:
--   Common spatial modulus for the negative-branch Rothe orbit
-- statement:
--   Let $m,\alpha,\gamma\ge1$ and $\chi\in\mathbb R$ be the parameters of the chemotaxis system, let $c$ be a real wave speed and $D$ a real parameter. Scalar data for the local steps on the negative branch consist of constants $\lambda>0$, $B\ge0$ and
--   $$
--   \Lambda=\frac{2B}{\sqrt{c^2+4\lambda}}\ge0,
--   $$
--   together with a further constant and positivity and smallness conditions that are not used here.
--
--   The bundle defines the modulus
--   $$
--   L=\max\{1,\Lambda\}.
--   $$
--   It states one auxiliary fact, namely $L\ge0$.
--
--   The constant $L$ is designated as the common spatial modulus of the kinked initial barrier and of every smooth successor in the Rothe orbit on the negative branch, chosen at least $1$ so that a single bound covers both.
-- source:
--   Chemotaxis/Paper1/WaveNegativePinnedSchauder.lean, lines 23-34, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d5.hex_67.Def_Chemotaxis_Paper1_WaveNegativeRotheParameters
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Common spatial modulus of the kinked initial barrier and every smooth
successor in the genuine negative-branch Rothe orbit. -/
def paperNegativePinnedOrbitModulus
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) : ℝ :=
  max 1 s.Λ
theorem paperNegativePinnedOrbitModulus_nonneg
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) :
    0 ≤ paperNegativePinnedOrbitModulus s :=
  le_trans zero_le_one (le_max_left 1 s.Λ)
end Chemotaxis.Paper1
end
end


