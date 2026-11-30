-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_hess.main_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:34:23.808796+00:00
-- url     : https://prove2.me/submissions/9cb54ddb-69e1-4684-96c1-a8cb168b4e02

import Mathlib
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
import Theorems.hex_ed.hex_54.Thm_PositivityTheory_Xgp_fib_hess_J_congr
import Theorems.hex_0d.hex_23.Thm_PositivityTheory_Xgp_fib_hess_J_add
import Theorems.hex_b7.hex_35.Thm_PositivityTheory_Xgp_fib_hess_J_mul
import Theorems.hex_2a.hex_09.Thm_PositivityTheory_Xgp_fib_hess_J_const
import Theorems.hex_3c.hex_69.Thm_PositivityTheory_Xgp_fib_hess_J_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace PositivityTheory.Xgp.fib_hess
theorem _root_.solution {z : E} {x w A00 A01 A10 A11 B00 upperOffDiagonalCoeff lowerOffDiagonalCoeff ToralGalois : E → ℝ} {x0 w0 : ℝ}
    {Lx Lw : E → ℝ} {a00 a01 a10 a11 b00 b01 b10 b11 : E → E → ℝ}
    (hx : J x z x0 Lx (fun _ _ => 0)) (hw : J w z w0 Lw (fun _ _ => 0))
    (h00 : J A00 z 1 (fun _ => 0) a00) (h01 : J A01 z 0 (fun _ => 0) a01)
    (h10 : J A10 z 0 (fun _ => 0) a10) (h11 : J A11 z 1 (fun _ => 0) a11)
    (k00 : J B00 z 0 (fun _ => 0) b00) (k01 : J upperOffDiagonalCoeff z 0 (fun _ => 0) b01)
    (k10 : J lowerOffDiagonalCoeff z 0 (fun _ => 0) b10) (k11 : J ToralGalois z 0 (fun _ => 0) b11)
    {φ : E → ℝ}
    (hφ : ∀ y, φ y = -Real.log (A00 y + x y * (A01 y + A10 y) + w y * (lowerOffDiagonalCoeff y + -upperOffDiagonalCoeff y)
        + (x y * x y + w y * w y) * A11 y)
      + (1 / 2) * Real.log (A00 y * A11 y + -(B00 y * ToralGalois y) + -(A01 y * A10 y) + upperOffDiagonalCoeff y * lowerOffDiagonalCoeff y)) :
    ContDiffAt ℝ 2 φ z ∧ ∀ u v, fderiv ℝ (fderiv ℝ φ) z u v =
      -((1 + (x0 ^ 2 + w0 ^ 2))⁻¹ * (a00 u v + x0 * (a01 u v + a10 u v) + w0 * (b10 u v - b01 u v)
          + (x0 ^ 2 + w0 ^ 2) * a11 u v + 2 * (Lx u * Lx v + Lw u * Lw v))
        - (2 * x0 * Lx u + 2 * w0 * Lw u) * (2 * x0 * Lx v + 2 * w0 * Lw v)
          / (1 + (x0 ^ 2 + w0 ^ 2)) ^ 2) + (1 / 2) * (a00 u v + a11 u v) := by
  have hh : J (fun y => A00 y + x y * (A01 y + A10 y) + w y * (lowerOffDiagonalCoeff y + -upperOffDiagonalCoeff y)
        + (x y * x y + w y * w y) * A11 y) z (1 + (x0 ^ 2 + w0 ^ 2))
        (fun u => 2 * x0 * Lx u + 2 * w0 * Lw u)
        (fun u v => a00 u v + x0 * (a01 u v + a10 u v) + w0 * (b10 u v - b01 u v)
          + (x0 ^ 2 + w0 ^ 2) * a11 u v + 2 * (Lx u * Lx v + Lw u * Lw v)) :=
    (((h00.add (hx.mul (h01.add h10))).add (hw.mul (k10.add k01.neg))).add
      (((hx.mul hx).add (hw.mul hw)).mul h11)).congr (by ring) (fun u => by ring)
      (fun u v => by ring)
  have hD : J (fun y => A00 y * A11 y + -(B00 y * ToralGalois y) + -(A01 y * A10 y) + upperOffDiagonalCoeff y * lowerOffDiagonalCoeff y) z 1
      (fun _ => 0) (fun u v => a00 u v + a11 u v) :=
    ((((h00.mul h11).add (k00.mul k11).neg).add (h01.mul h10).neg).add (k01.mul k10)).congr
      (by ring) (fun u => by ring) (fun u v => by ring)
  have hpos : (1 + (x0 ^ 2 + w0 ^ 2)) ≠ 0 := by positivity
  have hJ := (hh.log hpos).neg.add ((J.const (1 / 2 : ℝ) z).mul (hD.log one_ne_zero))
  obtain rfl : φ = _ := funext hφ
  refine ⟨hJ.cd, fun u v => (hJ.d2 u v).trans ?_⟩
  ring
end PositivityTheory.Xgp.fib_hess
