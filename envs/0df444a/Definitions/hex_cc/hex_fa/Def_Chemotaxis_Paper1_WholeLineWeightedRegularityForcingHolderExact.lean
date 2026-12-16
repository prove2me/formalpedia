-- Prove2me | Definitions.hex_cc.hex_fa.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityForcingHolderExact
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityForcingHolderExact
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:28.851008+00:00
-- url     : https://prove2.me/theorems/ccfaa000-4b19-5abb-a0b0-f7331f5f4d2d
-- title:
--   Squared Hölder modulus constants for the expanded forcing
-- statement:
--   Let $K_1,K_2,K_3,K_4$ be size bounds for the four flux coefficients in the order of the fields $W_x,W,Z_x,Z$, and let $K_R$ be the reaction coefficient bound. The coefficient modulus constants are $D_1,D_2,D_R$, the population field size bounds are $E_{W_x},E_W$, and the field modulus constants are $H_{W_x},H_W,H_{Z_x},H_Z$. The flux, reaction, and full forcing constants are defined by
--   $$
--   \begin{aligned}
--   C_D&=8\bigl(K_1^2H_{W_x}^2+D_1^2E_{W_x}^2+K_2^2H_W^2+D_2^2E_W^2+K_3^2H_{Z_x}^2+K_4^2H_Z^2\bigr),\\
--   C_R&=2\bigl(K_R^2H_W^2+D_R^2E_W^2\bigr),\\
--   C_F&=2\bigl(\chi^2C_D+C_R\bigr).
--   \end{aligned}
--   $$
--
--   These constants collect the coefficient and field contributions for squared time-increment estimates of the expanded forcing.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityForcingHolderExact.lean, lines 588-606, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter MeasureTheory Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Squared modulus constant for the four expanded flux products. -/
def weightedFluxHolderSquareConst
    (K₁ K₂ K₃ K₄ D₁ D₂ EWx EW HWx HW HZx HZ : ℝ) : ℝ :=
  8 * ((K₁ ^ 2 * HWx ^ 2 + D₁ ^ 2 * EWx ^ 2) +
    (K₂ ^ 2 * HW ^ 2 + D₂ ^ 2 * EW ^ 2) +
    K₃ ^ 2 * HZx ^ 2 + K₄ ^ 2 * HZ ^ 2)
/-- Squared modulus constant for the reaction product. -/
def weightedReactionHolderSquareConst
    (KR DR EW HW : ℝ) : ℝ :=
  2 * (KR ^ 2 * HW ^ 2 + DR ^ 2 * EW ^ 2)
/-- Squared modulus constant for the full expanded generator forcing. -/
def weightedGeneratorForcingHolderSquareConst
    (p : CMParams)
    (K₁ K₂ K₃ K₄ KR D₁ D₂ DR EWx EW HWx HW HZx HZ : ℝ) : ℝ :=
  2 * (p.χ ^ 2 * weightedFluxHolderSquareConst
      K₁ K₂ K₃ K₄ D₁ D₂ EWx EW HWx HW HZx HZ +
    weightedReactionHolderSquareConst KR DR EW HW)
end Chemotaxis.Paper1
end
end


