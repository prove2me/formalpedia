-- Prove2me | Definitions.hex_68.hex_ff.Def_Chemotaxis_Paper1_WavePositivePlateauComparison
-- name    : Chemotaxis_Paper1_WavePositivePlateauComparison
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:28.81959+00:00
-- url     : https://prove2.me/theorems/68ffe936-b70a-5ba3-ac74-10ca6afcc29f
-- title:
--   Height of the lower-barrier plateau
-- statement:
--   The plateau height associated with the chemotactic sensitivity $\chi$ is defined by
--   $$
--   h_{\mathrm{pl}}=\min\left\{1,\frac{1-2\chi}{2(1-\chi)^2}\right\}.
--   $$
--
--   This scalar specifies a conservative height for the constant portion of the positive lower barrier. The definition itself does not assert a barrier comparison.
-- source:
--   Chemotaxis/Paper1/WavePositivePlateauComparison.lean, lines 21-24, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- A conservative positive height for the constant part of the positive
lower barrier. -/
def paper1PositivePlateauFloor (p : CMParams) : ℝ :=
  min 1 ((1 - 2 * p.χ) / (2 * (1 - p.χ) ^ 2))
end Chemotaxis.Paper1
end
end


