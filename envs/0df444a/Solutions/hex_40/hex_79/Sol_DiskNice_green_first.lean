-- Prove2me | solution 1 for DiskNice.green_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:18:14.259539+00:00
-- url     : https://prove2.me/submissions/adfa3dd6-80a4-441e-b458-ab62c41bb08e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_ec.hex_af.Thm_laplacian_lincomb
public import Theorems.hex_8f.hex_a4.Thm_integral_first_green_disk
public import Theorems.hex_23.hex_6a.Thm_gradInner_self
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add
public import Theorems.hex_f6.hex_f8.Thm_DiskNice_smul
public import Theorems.hex_ae.hex_ef.Thm_DiskNice_continuousOn
public import Theorems.hex_ce.hex_53.Thm_DiskNice_laplacian_continuousOn
public import Theorems.hex_7d.hex_a2.Thm_DiskNice_fderiv_continuousOn
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_c2.hex_55.Thm_DiskNice_green_second
public import Theorems.hex_c9.hex_eb.Thm_DiskNice_integrableOn_ball_of_continuousOn
public import Theorems.hex_63.hex_11.Thm_DiskNice_setIntegral_lin3
public import Theorems.hex_05.hex_96.Thm_DiskNice_fderiv_add_of_mem

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (hw : DiskNice w) (hv : DiskNice v) :
    ∫ z in ball (0 : ℂ) 1, gradInner (fderiv ℝ w z) (fderiv ℝ v z) =
      -∫ z in ball (0 : ℂ) 1, w z * Laplacian.laplacian v z := by
  have hp := hw.add (hv.smul 1)
  have hm := hw.add (hv.smul (-1))
  have e1 : ∀ c : ℝ, ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ (fun y => w y + c * v y) z‖ ^ 2 =
      -∫ z in ball (0 : ℂ) 1, (w z + c * v z) *
        Laplacian.laplacian (fun y => w y + c * v y) z := by
    intro c
    obtain ⟨O, hO, hDO, hO2, h0⟩ := hw.add (hv.smul c)
    exact integral_first_green_disk hO hDO hO2 h0
  have hL : ∀ c : ℝ, ∀ z ∈ ball (0 : ℂ) 1, Laplacian.laplacian (fun y => w y + c * v y) z =
      Laplacian.laplacian w z + c * Laplacian.laplacian v z := by
    intro c z hz
    have := laplacian_lincomb 1 c (hw.contDiffAt (ball_subset_closedBall hz))
      (hv.contDiffAt (ball_subset_closedBall hz))
    simpa using this
  have hD : ∀ c : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (fun y => w y + c * v y) z‖ ^ 2 =
      ‖fderiv ℝ w z‖ ^ 2 + 2 * c * gradInner (fderiv ℝ w z) (fderiv ℝ v z) +
        c ^ 2 * ‖fderiv ℝ v z‖ ^ 2 := by
    intro c z hz
    rw [fderiv_add_of_mem hw hv (ball_subset_closedBall hz), ← gradInner_self, ← gradInner_self,
      ← gradInner_self]
    simp only [gradInner, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    ring
  have e2 : ∀ c : ℝ, ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ (fun y => w y + c * v y) z‖ ^ 2 =
      (∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ w z‖ ^ 2) +
        2 * c * (∫ z in ball (0 : ℂ) 1, gradInner (fderiv ℝ w z) (fderiv ℝ v z)) +
        c ^ 2 * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ v z‖ ^ 2 := by
    intro c
    have iw := integrableOn_ball_of_continuousOn (hw.fderiv_continuousOn.norm.pow 2)
    have iv := integrableOn_ball_of_continuousOn (hv.fderiv_continuousOn.norm.pow 2)
    have ig : IntegrableOn (fun z => gradInner (fderiv ℝ w z) (fderiv ℝ v z)) (ball (0 : ℂ) 1) :=
      integrableOn_ball_of_continuousOn (by
        unfold gradInner
        exact ((hw.fderiv_continuousOn.clm_apply continuousOn_const).mul
          (hv.fderiv_continuousOn.clm_apply continuousOn_const)).add
          ((hw.fderiv_continuousOn.clm_apply continuousOn_const).mul
          (hv.fderiv_continuousOn.clm_apply continuousOn_const)))
    rw [setIntegral_congr_fun measurableSet_ball (hD c)]
    simpa only [Pi.pow_apply] using setIntegral_lin3 iw ig iv (2 * c) (c ^ 2)
  have e3 : ∀ c : ℝ, ∫ z in ball (0 : ℂ) 1, (w z + c * v z) *
        Laplacian.laplacian (fun y => w y + c * v y) z =
      (∫ z in ball (0 : ℂ) 1, w z * Laplacian.laplacian w z) +
        c * ((∫ z in ball (0 : ℂ) 1, w z * Laplacian.laplacian v z) +
          ∫ z in ball (0 : ℂ) 1, v z * Laplacian.laplacian w z) +
        c ^ 2 * ∫ z in ball (0 : ℂ) 1, v z * Laplacian.laplacian v z := by
    intro c
    have i1 := integrableOn_ball_of_continuousOn (hw.continuousOn.mul hw.laplacian_continuousOn)
    have i2 := integrableOn_ball_of_continuousOn (hw.continuousOn.mul hv.laplacian_continuousOn)
    have i3 := integrableOn_ball_of_continuousOn (hv.continuousOn.mul hw.laplacian_continuousOn)
    have i4 := integrableOn_ball_of_continuousOn (hv.continuousOn.mul hv.laplacian_continuousOn)
    have hpt : ∀ z ∈ ball (0 : ℂ) 1, (w z + c * v z) *
        Laplacian.laplacian (fun y => w y + c * v y) z =
        w z * Laplacian.laplacian w z + c * (w z * Laplacian.laplacian v z +
          v z * Laplacian.laplacian w z) + c ^ 2 * (v z * Laplacian.laplacian v z) := by
      intro z hz; rw [hL c z hz]; ring
    rw [setIntegral_congr_fun measurableSet_ball hpt,
      setIntegral_lin3 (f := fun z => w z * Laplacian.laplacian w z)
        (g := fun z => w z * Laplacian.laplacian v z + v z * Laplacian.laplacian w z)
        (h := fun z => v z * Laplacian.laplacian v z) i1 (i2.add i3) i4,
      integral_add (f := fun z => w z * Laplacian.laplacian v z)
        (g := fun z => v z * Laplacian.laplacian w z) i2 i3]
  have hs := hw.green_second hv
  have k1 := e1 1
  have k2 := e1 (-1)
  rw [e2, e3] at k1 k2
  linarith
end DiskNice
