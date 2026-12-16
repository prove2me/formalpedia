-- Prove2me | Definitions.hex_31.hex_fe.Def_Chemotaxis_Paper1_WavePositiveStepComparison
-- name    : Chemotaxis_Paper1_WavePositiveStepComparison
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:23.410725+00:00
-- url     : https://prove2.me/theorems/31fe1001-5c51-5f88-82d1-202827edfd3a
-- title:
--   Comparison constants for positive implicit wave steps
-- statement:
--   For chemotaxis parameters $\alpha,\chi,m,\gamma$ and real inputs $M,K,c$, this collection defines the zeroth- and first-order comparison costs before and after the lower pin is available, together with an additional coefficient for the pinned step. Write $L_{\mathrm r}(\alpha,M)$ for the reaction Lipschitz quantity and $L_{\mathrm p}(a,M)$ for the power Lipschitz quantity of exponent $a$ at level $M$.
--   $$
--   \begin{aligned}
--   C_0&=L_{\mathrm r}(\alpha,M)+|\chi|M^\gamma L_{\mathrm p}(m,M)+|\chi|L_{\mathrm p}(m+\gamma,M),\\
--   C_{\mathrm{pin}}&=C_0+|\chi|mM^\gamma K(m-1)M^{m-1},\\
--   C_{\mathrm{pre}}&=C_0+|\chi|mM^\gamma K m M^{m-1},\\
--   E&=1+|c|+|\chi|mM^\gamma M^{m-1}.
--   \end{aligned}
--   $$
--
--   The two costs distinguish the comparison with a lower pin from the comparison that uses the upper barrier to control the Green derivative before the lower pin is known.
-- source:
--   Chemotaxis/Paper1/WavePositiveStepComparison.lean, lines 404-427, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Zeroth- and first-order comparison cost for a positive lower-pinned
paper step. -/
def paperPositivePinnedStepCmono
    (p : CMParams) (M K : ℝ) : ℝ :=
  reactionLip p.α M
    + |p.χ| * (M ^ p.γ) * rpowLip p.m M
    + |p.χ| * rpowLip (p.m + p.γ) M
    + |p.χ| * p.m * (M ^ p.γ) * K *
        (p.m - 1) * M ^ (p.m - 1)
/-- Comparison cost before the lower pin is known.  The Green derivative is
controlled by the upper barrier, producing the factor `m` in place of
`m - 1`. -/
def paperPositivePlateauStepCmono
    (p : CMParams) (M K : ℝ) : ℝ :=
  reactionLip p.α M
    + |p.χ| * (M ^ p.γ) * rpowLip p.m M
    + |p.χ| * rpowLip (p.m + p.γ) M
    + |p.χ| * p.m * (M ^ p.γ) * K *
        p.m * M ^ (p.m - 1)
def paperPositivePinnedStepE
    (p : CMParams) (c M : ℝ) : ℝ :=
  1 + |c| + |p.χ| * p.m * (M ^ p.γ) * M ^ (p.m - 1)
end Chemotaxis.Paper1
end
end


