-- Prove2me | solution 1 for Gleason.IsQuadraticLike.polar_smul_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T18:58:40.89893+00:00
-- url     : https://prove2.me/submissions/7a5f6130-2155-47e1-bee8-150ea9001192

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Theorems.hex_eb.hex_53.Thm_Gleason_additive_bounded_linear
public import Theorems.hex_3a.hex_07.Thm_Gleason_IsQuadraticLike_polar_add_left

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq
namespace Gleason.IsQuadraticLike
theorem _root_.solution (t : ℝ) (u v : EuclideanSpace ℂ (Fin N)) :
    polar q (((t : ℝ) : ℂ) • u) v = t * polar q u v := by
  have hadd : ∀ s r : ℝ, polar q ((((s + r : ℝ)) : ℂ) • u) v
      = polar q (((s : ℝ) : ℂ) • u) v + polar q (((r : ℝ) : ℂ) • u) v := by
    intro s r
    rw [show (((s + r : ℝ)) : ℂ) • u = ((s : ℝ) : ℂ) • u + ((r : ℝ) : ℂ) • u from by
      push_cast; rw [add_smul], hq.polar_add_left]
  have hbound : ∀ s : ℝ, |s| ≤ 1 → |polar q (((s : ℝ) : ℂ) • u) v| ≤ (‖u‖ + ‖v‖) ^ 2 := by
    intro s hs
    have hsn : ‖((s : ℝ) : ℂ) • u‖ ≤ ‖u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [norm_nonneg u, abs_nonneg s]
    have hp : ‖((s:ℝ):ℂ) • u + v‖ ≤ ‖u‖ + ‖v‖ := le_trans (norm_add_le _ _) (by linarith)
    have hm : ‖((s:ℝ):ℂ) • u - v‖ ≤ ‖u‖ + ‖v‖ := le_trans (norm_sub_le _ _) (by linarith)
    have h1 := hq.nonneg (((s:ℝ):ℂ) • u + v)
    have h2 := hq.nonneg (((s:ℝ):ℂ) • u - v)
    have h3 := hq.le_normSq (((s:ℝ):ℂ) • u + v)
    have h4 := hq.le_normSq (((s:ℝ):ℂ) • u - v)
    rw [abs_le, polar]
    constructor
    · nlinarith [norm_nonneg (((s:ℝ):ℂ) • u - v), norm_nonneg u, norm_nonneg v]
    · nlinarith [norm_nonneg (((s:ℝ):ℂ) • u + v), norm_nonneg u, norm_nonneg v]
  have hlin := additive_bounded_linear (fun s : ℝ => polar q (((s : ℝ) : ℂ) • u) v) hadd
    hbound t
  simpa using hlin
end Gleason.IsQuadraticLike
