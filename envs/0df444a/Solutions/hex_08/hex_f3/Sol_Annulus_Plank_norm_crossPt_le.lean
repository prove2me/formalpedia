-- Prove2me | solution 1 for Annulus.Plank.norm_crossPt_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:11.930323+00:00
-- url     : https://prove2.me/submissions/0267a9d1-0bba-4290-a3f7-48285068f251

module
public import Definitions.hex_b3.hex_15.Def_PlanksLean_Overlap_Defs
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Theorems.hex_9e.hex_a8.Thm_Annulus_Plank_sin_ang_pos
public import Theorems.hex_49.hex_bd.Thm_Annulus_Plank_abs_inner_n_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution {P Q : Plank} (h : P.ang Q ≠ 0) :
    ‖P.crossPt Q‖ ≤ |P.mid| + (|Q.mid| + |P.mid|) / |inner ℝ (J P.n) Q.n| := by
  have hs := P.sin_ang_pos h
  have hc : |inner ℝ P.n Q.n| ≤ 1 := P.abs_inner_n_le Q
  unfold crossPt
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, P.norm_n, norm_J, P.norm_n, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_div]
  gcongr
  calc |Q.mid - P.mid * inner ℝ P.n Q.n| ≤ |Q.mid| + |P.mid * inner ℝ P.n Q.n| := abs_sub _ _
    _ ≤ |Q.mid| + |P.mid| := by
        rw [abs_mul]; gcongr; nlinarith [abs_nonneg P.mid]
end Annulus.Plank
