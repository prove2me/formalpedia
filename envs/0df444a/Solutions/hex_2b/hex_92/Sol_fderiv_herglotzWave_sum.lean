-- Prove2me | solution 1 for fderiv_herglotzWave_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:54.319464+00:00
-- url     : https://prove2.me/submissions/946475dd-8510-42c4-9810-af77a0cc27f7

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_b2.hex_f5.Thm_herglotzDir_sum
public import Theorems.hex_cd.hex_92.Thm_fderiv_herglotzWave_apply
public import Theorems.hex_ae.hex_e0.Thm_herglotzVec_sum


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {m : ℕ} (k : ℝ) (a : Fin m → CircFun) (c : Fin m → ℂ) (z w : ℂ) :
    fderiv ℝ (herglotzWave k (∑ i, c i • a i)) z w =
      ∑ i, c i * fderiv ℝ (herglotzWave k (a i)) z w := by
  simp only [fderiv_herglotzWave_apply, herglotzVec_sum, herglotzDir_sum, map_sum, map_smul,
    smul_eq_mul]
  rw [lp.coeFn_sum]
  simp only [lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
