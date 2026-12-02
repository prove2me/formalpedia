-- Prove2me | solution 1 for DeGiorgi.one_le_C_weakHarnack
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:48:42.623665+00:00
-- url     : https://prove2.me/submissions/bfd33bd5-53f0-414e-be11-3be6f8924965

import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_03.hex_73.Def_DeGiorgi_Crossover
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Theorems.hex_4c.hex_57.Thm_P2M_DeGiorgi_c_crossover__pos_46ce3ace84fa
import Theorems.hex_46.hex_12.Thm_P2M_DeGiorgi_c_crossover__lt_one_8327d6e34b8a
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_81.hex_b1.Thm_DeGiorgi_moserChi_pos
import Theorems.hex_ce.hex_82.Thm_DeGiorgi_one_le_C_weakHarnack0
import Theorems.hex_b9.hex_5f.Thm_DeGiorgi_one_le_C_weakHarnack0Forward
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
import Theorems.hex_8a.hex_6c.Thm_P2M_DeGiorgi_one_le_C_crossover__dc54bb7df5b0
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827


section
noncomputable section
open MeasureTheory Metric
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
private theorem one_le_C_chainMain (hd : 2 < (d : ℝ)) : 1 ≤ C_chainMain (d := d) hd := by
  unfold C_chainMain
  have h0 : 1 ≤ C_weakHarnack0Forward (d := d) hd :=
    one_le_C_weakHarnack0Forward (d := d) hd
  have h1 : 1 ≤ C_weakHarnack0 (d := d) ^ 3 := by
    have := one_le_C_weakHarnack0 (d := d)
    nlinarith [this, sq_nonneg (C_weakHarnack0 (d := d))]
  have h01 : 1 ≤ C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 := by
    nlinarith [h0, h1]
  have h01_nonneg : 0 ≤ C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) h01
  have hgeom : 1 ≤ C_chainGeom (d := d) hd := by
    unfold C_chainGeom
    have h1 :
        1 ≤ (((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 := by
      have hbase : 1 ≤ ((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1 := by
        have hnonneg : 0 ≤ ((1 / 2 : ℝ) ^ (-(d : ℝ))) := by
          positivity
        linarith
      nlinarith [hbase]
    have h2 :
        1 ≤ (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 := by
      have hbase : 1 ≤ volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1 := by
        have hnonneg : 0 ≤ volume.real (ball (0 : E) (1 / 2 : ℝ)) := by
          exact measureReal_nonneg
        linarith
      nlinarith [hbase]
    have h3 :
        1 ≤
          (c_crossover' d ^ 2 + 1) ^
            ((((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2)) := by
      have hbase : 1 ≤ c_crossover' d ^ 2 + 1 := by
        have hnonneg : 0 ≤ c_crossover' d ^ 2 := sq_nonneg _
        linarith
      have hexp_nonneg :
          0 ≤ (((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2) := by
        have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
        positivity
      exact Real.one_le_rpow hbase hexp_nonneg
    have h4 : 1 ≤ (2 : ℝ) ^ ((d : ℝ) * moserChi d) := by
      have hexp_nonneg : 0 ≤ (d : ℝ) * moserChi d := by
        have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
        positivity
      exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hexp_nonneg
    have h12 :
        1 ≤
          (((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
            (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 := by
      nlinarith [h1, h2]
    have h12_nonneg :
        0 ≤
          (((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
            (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 := by
      positivity
    calc
      (1 : ℝ)
          ≤ (((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
              (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 := h12
      _ = ((((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
              (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2) * 1 := by ring
      _ ≤ ((((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
              (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2) *
            (c_crossover' d ^ 2 + 1) ^
              ((((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2)) := by
            exact mul_le_mul_of_nonneg_left h3 h12_nonneg
      _ = ((((1 / 2 : ℝ) ^ (-(d : ℝ))) + 1) ^ 2 *
              (volume.real (ball (0 : E) (1 / 2 : ℝ)) + 1) ^ 2 *
              (c_crossover' d ^ 2 + 1) ^
                ((((d : ℝ) * moserChi d) / 2) + ((d : ℝ) / 2))) := by
            ring
  have hmid_nonneg : 0 ≤
      C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 * C_crossover' d := by
    have hcross_nonneg : 0 ≤ C_crossover' d := le_trans (by norm_num) one_le_C_crossover'
    exact mul_nonneg h01_nonneg hcross_nonneg
  calc
    (1 : ℝ) ≤ C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 := h01
    _ = (C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3) * 1 := by ring
    _ ≤ (C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3) * C_crossover' d := by
        exact mul_le_mul_of_nonneg_left one_le_C_crossover' h01_nonneg
    _ = (C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 * C_crossover' d) * 1 := by ring
    _ ≤ (C_weakHarnack0Forward (d := d) hd * C_weakHarnack0 d ^ 3 * C_crossover' d) *
          C_chainGeom (d := d) hd := by
        exact mul_le_mul_of_nonneg_left hgeom hmid_nonneg
private theorem C_chainMain_le_C_chain (hd : 2 < (d : ℝ)) :
    C_chainMain (d := d) hd ≤ C_chain (d := d) hd := by
  let β : ℝ := (d : ℝ) * moserChi d
  have hβ_nonneg : 0 ≤ β := by
    dsimp [β]
    have hchi_pos : 0 < moserChi d := moserChi_pos (d := d) hd
    positivity
  have hmain_nonneg : 0 ≤ C_chainMain (d := d) hd := by
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_C_chainMain (d := d) hd)
  have hbase_pos : 0 < (1 - c_crossover' d) / 2 := by
    have hc_lt_one : c_crossover' d < 1 := c_crossover'_lt_one (d := d)
    linarith
  have hpow_pos : 0 < ((1 - c_crossover' d) / 2) ^ β := by
    exact Real.rpow_pos_of_pos hbase_pos _
  have hbase_le_one : (1 - c_crossover' d) / 2 ≤ 1 := by
    have hc_pos : 0 < c_crossover' d := c_crossover'_pos (d := d)
    linarith
  have hpow_le_one : ((1 - c_crossover' d) / 2) ^ β ≤ 1 := by
    exact Real.rpow_le_one hbase_pos.le hbase_le_one hβ_nonneg
  have hinv_ge_one : 1 ≤ (((1 - c_crossover' d) / 2) ^ β)⁻¹ := by
    exact (one_le_inv₀ hpow_pos).2 hpow_le_one
  calc
    C_chainMain (d := d) hd
        = C_chainMain (d := d) hd * 1 := by ring
    _ ≤ C_chainMain (d := d) hd * (((1 - c_crossover' d) / 2) ^ β)⁻¹ := by
          exact mul_le_mul_of_nonneg_left hinv_ge_one hmain_nonneg
    _ = C_chain (d := d) hd := by
          unfold C_chain
          simp [β]
private theorem one_le_C_chain (hd : 2 < (d : ℝ)) : 1 ≤ C_chain (d := d) hd := by
  exact le_trans (one_le_C_chainMain (d := d) hd) (C_chainMain_le_C_chain (d := d) hd)
set_option maxHeartbeats 755000
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) : 1 ≤ C_weakHarnack (d := d) hd := by
  unfold C_weakHarnack
  have hexp_nonneg : 0 ≤ 1 / c_crossover' d := by
    exact div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (c_crossover'_pos (d := d)).le
  exact Real.one_le_rpow (one_le_C_chain (d := d) hd) hexp_nonneg
end DeGiorgi
