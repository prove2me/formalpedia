-- Prove2me | solution 1 for FD1D.bellmanPolynomial_nonnegative_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:59:33.352853+00:00
-- url     : https://prove2.me/submissions/8b999b1d-d244-44b0-9880-d65b7dc6d5f6

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_81.hex_ba.Thm_FD1D_BellmanCertificate_chartEndpoint_nonnegative
import Theorems.hex_eb.hex_43.Thm_FD1D_BellmanCertificate_chartOne_nonnegative
import Theorems.hex_bd.hex_59.Thm_FD1D_BellmanCertificate_chartPlus_nonnegative
import Theorems.hex_dd.hex_5d.Thm_FD1D_BellmanCertificate_chartThree_nonnegative
import Theorems.hex_c8.hex_29.Thm_FD1D_BellmanCertificate_chartTwo_nonnegative
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_7b.hex_a3.Thm_FD1D_BellmanCertificate_eval3_U
import Theorems.hex_a4.hex_e7.Thm_FD1D_BellmanCertificate_eval3_V
import Theorems.hex_ff.hex_53.Thm_FD1D_BellmanCertificate_eval3_Z
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_34.hex_4a.Thm_FD1D_BellmanCertificate_eval3_fifty
import Theorems.hex_c5.hex_90.Thm_FD1D_BellmanCertificate_eval3_four
import Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
import Theorems.hex_27.hex_74.Thm_FD1D_BellmanCertificate_eval3_one
import Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
import Theorems.hex_d5.hex_66.Thm_FD1D_BellmanCertificate_eval3_seven
import Theorems.hex_c7.hex_08.Thm_FD1D_BellmanCertificate_eval3_sixHundred
import Theorems.hex_d4.hex_a7.Thm_FD1D_BellmanCertificate_eval3_sub
import Theorems.hex_7e.hex_76.Thm_FD1D_BellmanCertificate_eval3_three
import Theorems.hex_1b.hex_a1.Thm_FD1D_BellmanCertificate_eval3_twelve
import Theorems.hex_16.hex_4e.Thm_FD1D_BellmanCertificate_eval3_twentyFive
import Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
import Theorems.hex_99.hex_fb.Thm_FD1D_BellmanCertificate_eval3_zero
import Theorems.hex_fe.hex_cb.Thm_FD1D_BellmanCertificate_projectiveBellmanRealAt_eq
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_pow
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_pow
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval3_U
attribute [local simp] FD1D.BellmanCertificate.eval3_V
attribute [local simp] FD1D.BellmanCertificate.eval3_Z
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_fifty
attribute [local simp] FD1D.BellmanCertificate.eval3_four
attribute [local simp] FD1D.BellmanCertificate.eval3_mul
attribute [local simp] FD1D.BellmanCertificate.eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_one
attribute [local simp] FD1D.BellmanCertificate.eval3_pow
attribute [local simp] FD1D.BellmanCertificate.eval3_seven
attribute [local simp] FD1D.BellmanCertificate.eval3_sixHundred
attribute [local simp] FD1D.BellmanCertificate.eval3_sub
attribute [local simp] FD1D.BellmanCertificate.eval3_three
attribute [local simp] FD1D.BellmanCertificate.eval3_twelve
attribute [local simp] FD1D.BellmanCertificate.eval3_twentyFive
attribute [local simp] FD1D.BellmanCertificate.eval3_two
attribute [local simp] FD1D.BellmanCertificate.eval3_zero


section
namespace FD1D
noncomputable section
private theorem chartPlus_nonnegative
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ chartPlus u v z := by
  have hden : 2 * (1 + u) ≠ 0 := by positivity
  have h := BellmanCertificate.chartPlus_nonnegative hu hv hz
  rw [BellmanCertificate.projectiveBellmanRealAt_eq hden] at h
  simpa [chartPlus, bellmanPolynomial,
    BellmanCertificate.bellmanRealAt] using h
private theorem chartOne_nonnegative
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ chartOne u v z := by
  simpa [chartOne, bellmanPolynomial,
    BellmanCertificate.bellmanRealAt] using
      BellmanCertificate.chartOne_nonnegative hu hv hz
private theorem chartTwo_nonnegative
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ chartTwo u v z := by
  simpa [chartTwo, bellmanPolynomial,
    BellmanCertificate.bellmanRealAt] using
      BellmanCertificate.chartTwo_nonnegative hu hv hz
private theorem chartThree_nonnegative
    {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ chartThree u v z := by
  simpa [chartThree, bellmanPolynomial,
    BellmanCertificate.bellmanRealAt] using
      BellmanCertificate.chartThree_nonnegative hu hv hz
private theorem chartPlus_endpoint_nonnegative
    {v z : ℝ} (hv : 0 ≤ v) (hz : 0 ≤ z) :
    0 ≤ bellmanPolynomial (2 * v + z) (1 / 2) v := by
  have h :=
    BellmanCertificate.chartEndpoint_nonnegative hv hz
  rw [BellmanCertificate.projectiveBellmanRealAt_eq
    (by norm_num : (2 : ℝ) ≠ 0)] at h
  have hprod :
      0 ≤ (2 : ℝ) ^ 5 *
        bellmanPolynomial (2 * v + z) (1 / 2) v := by
    simpa [bellmanPolynomial, BellmanCertificate.bellmanRealAt] using h
  exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ 5)).mp
    hprod
end
end FD1D
end

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {s r v : ℝ}
    (_hs : 0 ≤ s) (hrLower : -s ≤ r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2) :
    0 ≤ bellmanPolynomial s r v := by
  by_cases hr : 0 ≤ r
  · by_cases hend : r = 1 / 2
    · subst r
      have hz : 0 ≤ s - 2 * v := by linarith
      simpa [show 2 * v + (s - 2 * v) = s by ring] using
        chartPlus_endpoint_nonnegative hv hz
    · have hrStrict : r < 1 / 2 := lt_of_le_of_ne hrUpper hend
      let u := 2 * r / (1 - 2 * r)
      let z := s - 2 * v
      have hbase : 0 < 1 - 2 * r := by linarith
      have hu : 0 ≤ u := by
        dsimp [u]
        positivity
      have hz : 0 ≤ z := by
        dsimp [z]
        linarith
      have hsCoord : 2 * v + z = s := by
        dsimp [z]
        ring
      have hrCoord : u / (2 * (1 + u)) = r := by
        dsimp [u]
        field_simp
        ring
      have hchart := chartPlus_nonnegative hu hv hz
      rw [chartPlus, hsCoord, hrCoord] at hchart
      have hscale : 0 < (2 * (1 + u)) ^ 5 := by positivity
      exact (mul_nonneg_iff_of_pos_left hscale).mp hchart
  · have hrNonpos : r ≤ 0 := le_of_not_ge hr
    let k : ℝ := -r
    have hk : 0 ≤ k := by
      dsimp [k]
      linarith
    have hkUpper : k ≤ s := by
      dsimp [k]
      linarith
    have hzBase : 0 ≤ s - 2 * v := by linarith
    by_cases hkOne : k ≤ v
    · let u := k
      let v' := v - k
      let z := s - 2 * v
      have hu : 0 ≤ u := by simpa [u] using hk
      have hv' : 0 ≤ v' := by
        dsimp [v']
        linarith
      have hz : 0 ≤ z := by
        dsimp [z]
        linarith
      have hsCoord : 2 * u + 2 * v' + z = s := by
        dsimp [u, v', z]
        ring
      have hrCoord : -u = r := by
        dsimp [u, k]
        ring
      have hvCoord : u + v' = v := by
        dsimp [u, v']
        ring
      simpa [chartOne, hsCoord, hrCoord, hvCoord] using
        chartOne_nonnegative hu hv' hz
    · have hvk : v ≤ k := le_of_not_ge hkOne
      by_cases hkTwo : k ≤ 2 * v
      · let u := k - v
        let v' := 2 * v - k
        let z := s - 2 * v
        have hu : 0 ≤ u := by
          dsimp [u]
          linarith
        have hv' : 0 ≤ v' := by
          dsimp [v']
          linarith
        have hz : 0 ≤ z := by simpa [z] using hzBase
        have hsCoord : 2 * u + 2 * v' + z = s := by
          dsimp [u, v', z]
          ring
        have hrCoord : -2 * u - v' = r := by
          dsimp [u, v', k]
          ring
        have hvCoord : u + v' = v := by
          dsimp [u, v']
          ring
        have hchart := chartTwo_nonnegative hu hv' hz
        rw [chartTwo] at hchart
        convert hchart using 1 <;>
          dsimp [u, v', z, k] <;>
          ring
      · have hTwoK : 2 * v ≤ k := le_of_not_ge hkTwo
        let u := k - 2 * v
        let z := s - k
        have hu : 0 ≤ u := by
          dsimp [u]
          linarith
        have hz : 0 ≤ z := by
          dsimp [z]
          linarith
        have hsCoord : u + 2 * v + z = s := by
          dsimp [u, z]
          ring
        have hrCoord : -u - 2 * v = r := by
          dsimp [u, k]
          ring
        simpa [chartThree, hsCoord, hrCoord] using
          chartThree_nonnegative hu hv hz
end FD1D
