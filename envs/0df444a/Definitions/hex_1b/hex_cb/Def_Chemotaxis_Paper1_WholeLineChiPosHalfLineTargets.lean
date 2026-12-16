-- Prove2me | Definitions.hex_1b.hex_cb.Def_Chemotaxis_Paper1_WholeLineChiPosHalfLineTargets
-- name    : Chemotaxis_Paper1_WholeLineChiPosHalfLineTargets
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:03:46.001974+00:00
-- url     : https://prove2.me/theorems/1bcb9d0f-fd6f-554f-a00e-d032173fc34f
-- title:
--   Buffered half-line targets and tail-adjusted rates
-- statement:
--   The targets for a buffered round inherit the alternating rectangle targets with tolerance $\delta/2$. They require the finite floor $L<1$ and finite ceiling $A>1$, and record finite-target gap estimates and positivity of the unbuffered rates. Write $g_-(M,L)$ and $g_+(\ell,A)$ for the floor and ceiling equilibrium residuals. For tail factor $\tau$, global bound $G$, and barrier heights $C$ and $D$, the tail-adjusted reserves $R_-$ and $R_+$ and the associated rates $r_-$ and $r_+$ are defined by
--   $$
--   \begin{aligned}
--   R_-&=g_-(M,L)-\chi L^{m-1}\tau G^\gamma,& r_-&=\frac{C R_-}{L-C+1},\\
--   R_+&=g_+(\ell,A)-\chi D^{m-1}\tau\ell^\gamma,& r_+&=\frac{A R_+}{D-A+1}.
--   \end{aligned}
--   $$
--
--   The reserves quantify what remains of each scalar gap after accounting for the far-field elliptic contribution. On the ceiling side the deduction uses the barrier height $D$ for the interval from $A$ to $D$. The rates convert the remaining reserves into coefficients for the buffered barriers.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosHalfLineTargets.lean, lines 21-284, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6b.hex_d9.Def_Chemotaxis_Paper1_WholeLineChiPosRectangleTargets
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Target data for one buffered half-line round.  Its inherited rectangle
target uses `delta / 2`; the additional fields expose the strict finite-target
bounds, the finite gap estimates, and positivity of the unbuffered barrier
rates. -/
structure ChiPosHalfLineRoundTargets
    (p : CMParams) (ell M delta : ℝ) extends
      ChiPosRectangleRoundTargets p ell M (delta / 2) where
  L_lt_one : L < 1
  one_lt_A : 1 < A
  floor_gap_pos : 0 < chiPosFloorGap p M L
  floor_gap_le_half : chiPosFloorGap p M L ≤ delta / 2
  ceiling_gap_pos : 0 < chiPosCeilingGap p L A
  ceiling_gap_le_half : chiPosCeilingGap p L A ≤ delta / 2
  Lraw_lt_one : Lraw < 1
  one_lt_Araw : 1 < Araw
  floor_rate_pos :
    0 < chiPosRectangleFloorRate p M ell Lraw
  ceiling_rate_pos :
    0 < chiPosRectangleCeilingRate p L Araw M
/-- The floor gap remaining after paying the far-field resolver tail. -/
def chiPosHalfLineFloorReserve
    (p : CMParams) (M L tau G : ℝ) : ℝ :=
  chiPosFloorGap p M L -
    p.χ * L ^ (p.m - 1) * tau * G ^ p.γ
/-- Floor relaxation rate obtained from the tail-adjusted reserve. -/
def chiPosHalfLineFloorRate
    (p : CMParams) (M C L tau G : ℝ) : ℝ :=
  C * chiPosHalfLineFloorReserve p M L tau G / (L - C + 1)
/-- The ceiling gap remaining after reserving the worst barrier-height tail
over the interval from `A` to `D`. -/
def chiPosHalfLineCeilingReserve
    (p : CMParams) (ell A D tau : ℝ) : ℝ :=
  chiPosCeilingGap p ell A -
    p.χ * D ^ (p.m - 1) * tau * ell ^ p.γ
/-- Ceiling relaxation rate obtained from the tail-adjusted reserve. -/
def chiPosHalfLineCeilingRate
    (p : CMParams) (ell A D tau : ℝ) : ℝ :=
  A * chiPosHalfLineCeilingReserve p ell A D tau / (D - A + 1)
end Chemotaxis.Paper1
end
end


