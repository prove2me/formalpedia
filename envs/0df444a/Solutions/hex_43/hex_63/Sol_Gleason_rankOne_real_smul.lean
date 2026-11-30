-- Prove2me | solution 1 for Gleason.rankOne_real_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:55:30.137094+00:00
-- url     : https://prove2.me/submissions/8be49ce1-69f5-4457-a74b-e44db4efe416

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (r : ℝ) (v : EuclideanSpace ℂ (Fin N)) :
    rankOne ((r : ℂ) • v) = ((r ^ 2 : ℝ) : ℂ) • rankOne v := by
  ext a c
  simp only [rankOne, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, PiLp.smul_apply,
    smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
  push_cast
  ring
end Gleason
