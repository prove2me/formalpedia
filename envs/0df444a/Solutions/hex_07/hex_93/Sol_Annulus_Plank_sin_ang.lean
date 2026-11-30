-- Prove2me | solution 1 for Annulus.Plank.sin_ang
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:05:58.663864+00:00
-- url     : https://prove2.me/submissions/e243c2b0-de18-443c-aeb3-e530f79041da

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_f2.hex_70.Thm_Annulus_inner_sq_add_inner_J_sq

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
open Annulus.Plank
namespace Annulus.Plank
theorem _root_.solution (P Q : Plank) : Real.sin (P.ang Q) = |inner ℝ (J P.n) Q.n| := by
  rw [ang, Real.sin_arccos, sq_abs]
  have h := inner_sq_add_inner_J_sq P.n Q.n
  rw [P.norm_n, Q.norm_n] at h
  rw [show 1 - inner ℝ P.n Q.n ^ 2 = inner ℝ (J P.n) Q.n ^ 2 by nlinarith,
    Real.sqrt_sq_eq_abs]
end Annulus.Plank
