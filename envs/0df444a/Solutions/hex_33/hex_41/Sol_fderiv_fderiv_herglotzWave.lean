-- Prove2me | solution 1 for fderiv_fderiv_herglotzWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:32:37.495267+00:00
-- url     : https://prove2.me/submissions/a2b7b2d2-6228-42cb-befa-c455ba0c4fe8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_c3.hex_eb.Thm_contDiff_herglotzWave
public import Theorems.hex_d7.hex_2e.Thm_P2M_fderiv_herglotzWave_apply__25bdd0304b57
public import Theorems.hex_07.hex_d5.Thm_hasFDerivAt_herglotzDir


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (a : CircFun) (z v w : ℂ) :
    fderiv ℝ (fderiv ℝ (herglotzWave k a)) z v w =
      circCoeff 0 (herglotzDir k a z * herglotzPhase k v * herglotzPhase k w) := by
  have hd : Differentiable ℝ (fderiv ℝ (herglotzWave k a)) :=
      ((contDiff_herglotzWave k a).fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num)
  have h1 : fderiv ℝ (fun y => fderiv ℝ (herglotzWave k a) y w) z =
      (fderiv ℝ (fderiv ℝ (herglotzWave k a)) z).flip w := by
    rw [fderiv_clm_apply (hd z) (differentiableAt_const w)]
    simp
  have h2 : HasFDerivAt (fun y => fderiv ℝ (herglotzWave k a) y w)
      (((circCoeff 0).restrictScalars ℝ) ∘L
        ((ContinuousLinearMap.mul ℝ CircFun).flip (herglotzPhase k w)) ∘L
        ((ContinuousLinearMap.mul ℝ CircFun (herglotzDir k a z)) ∘L herglotzPhase k)) z := by
    simp_rw [fderiv_herglotzWave_apply']
    exact ((circCoeff 0).restrictScalars ℝ).hasFDerivAt.comp z
      (((ContinuousLinearMap.mul ℝ CircFun).flip (herglotzPhase k w)).hasFDerivAt.comp z
        (hasFDerivAt_herglotzDir k a z))
  have := congrArg (fun L => L v) (h1.symm.trans h2.fderiv)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.coe_restrictScalars'] at this
  exact this
