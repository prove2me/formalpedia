-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.kernelGradient_cocoercive_on_unit_of_hessian_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:54:59.815495+00:00
-- url     : https://prove2.me/submissions/b0e12feb-9663-48a2-af00-7671d9907e1f

import Definitions.hex_c9.hex_80.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelHessianStructure
import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
import Theorems.hex_39.hex_4a.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_sq_intervalIntegral_le_integral_sq
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_17.hex_38.Thm_O3_pairing_comm
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d3.hex_f5.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_convexOn_lpNorm
import Theorems.hex_75.hex_48.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernelHessian_cauchy_schwarz
import Theorems.hex_db.hex_aa.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernelHessian_quadratic_nonneg
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_a3.hex_c0.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_continuous_kernelHessian
import Theorems.hex_7b.hex_c6.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_hasFDerivAt_kernelGradientVector
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_fd.hex_81.Thm_V7_normingDirection_correct
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped Interval
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    {p r theta M : ℝ}
    (hp : 1 < p) (hr : 2 < r) (htheta : 1 < theta)
    (htr : 2 * theta < r) (hM : 0 ≤ M) {d : ℕ}
    (hbound : ∀ z e : Point d, lpNorm p z ≤ 1 →
      O3.pairing e (kernelHessian r theta z e) ≤
        M * lpNorm p e ^ (2 : ℕ)) :
    KernelCocoerciveOnUnit p M (kernelGradientVector (d := d) r theta) := by
  intro u w hu hw
  let h : Point d := u - w
  let D : Point d := kernelGradientVector r theta u -
    kernelGradientVector r theta w
  let G : ℝ := lpNorm (conjugateExponent p) D
  by_cases hD : D = 0
  · change G ^ (2 : ℕ) ≤ M * O3.pairing D h
    rw [hD]
    simp [G, hD, h, O3.pairing, O3.lpNorm_zero
      (lt_trans zero_lt_one (O3.one_lt_conjugateExponent hp))]
  · have hG : 0 < G := O3.lpNorm_pos_of_ne_zero hD
    let e : Point d := normingDirection (conjugateExponent p) D
    have heData := normingDirection_correct p hp d D hG
    have heNorm : lpNorm p e = 1 := by simpa [e] using heData.1
    have hePair : O3.pairing D e = G := by simpa [e, G] using heData.2
    let path : ℝ → Point d := AffineMap.lineMap w u
    let X : ℝ → ℝ := fun t ↦
      O3.pairing e (kernelHessian r theta (path t) h)
    let A : ℝ → ℝ := fun t ↦
      O3.pairing h (kernelHessian r theta (path t) h)
    let Fe : ℝ → ℝ := fun t ↦
      O3.pairing e (kernelGradientVector r theta (path t))
    let Fh : ℝ → ℝ := fun t ↦
      O3.pairing h (kernelGradientVector r theta (path t))
    have hpath : Continuous path := by
      dsimp [path]
      fun_prop
    have hH : Continuous (fun t ↦ kernelHessian r theta (path t)) :=
      (continuous_kernelHessian hr htheta htr).comp hpath
    have hHh : Continuous (fun t ↦ kernelHessian r theta (path t) h) :=
      hH.clm_apply continuous_const
    have hX : Continuous X := by
      simpa [X, Function.comp_def, pairingCLM_apply] using
        (pairingCLM e).continuous.comp hHh
    have hA : Continuous A := by
      simpa [A, Function.comp_def, pairingCLM_apply] using
        (pairingCLM h).continuous.comp hHh
    have hpathUnit : ∀ t ∈ Set.Icc (0 : ℝ) 1, lpNorm p (path t) ≤ 1 := by
      intro t ht
      have hn := (convexOn_lpNorm (d := d) hp.le).2
        (Set.mem_univ w) (Set.mem_univ u) (sub_nonneg.mpr ht.2)
        ht.1 (by ring : (1 - t) + t = 1)
      have hline : path t = (1 - t) • w + t • u := by
        funext i
        simp [path, AffineMap.lineMap_apply]
        ring
      rw [hline]
      calc
        lpNorm p ((1 - t) • w + t • u) ≤
            (1 - t) * lpNorm p w + t * lpNorm p u := by
          simpa [smul_eq_mul] using hn
        _ ≤ (1 - t) * 1 + t * 1 := by
          gcongr
          · exact sub_nonneg.mpr ht.2
          · exact ht.1
        _ = 1 := by ring
    have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        X t ^ (2 : ℕ) ≤ M * A t := by
      intro t ht
      have hcs := kernelHessian_cauchy_schwarz hr htheta htr
        (path t) e h
      have hdiag := hbound (path t) e (hpathUnit t ht)
      have hAnonneg := kernelHessian_quadratic_nonneg hr htheta htr
        (path t) h
      change X t ^ (2 : ℕ) ≤
        O3.pairing e (kernelHessian r theta (path t) e) * A t at hcs
      change O3.pairing e (kernelHessian r theta (path t) e) ≤
        M * lpNorm p e ^ (2 : ℕ) at hdiag
      change 0 ≤ A t at hAnonneg
      rw [heNorm] at hdiag
      norm_num at hdiag
      nlinarith [mul_le_mul_of_nonneg_right hdiag hAnonneg]
    have hXsqInt : IntervalIntegrable (fun t ↦ X t ^ (2 : ℕ))
        MeasureTheory.volume 0 1 := hX.pow 2 |>.intervalIntegrable _ _
    have hAInt : IntervalIntegrable A MeasureTheory.volume 0 1 :=
      hA.intervalIntegrable _ _
    have hintMono : (∫ t in (0 : ℝ)..1, X t ^ (2 : ℕ)) ≤
        ∫ t in (0 : ℝ)..1, M * A t := by
      exact intervalIntegral.integral_mono_on (by norm_num) hXsqInt
        (hAInt.const_mul M) hpoint
    have hlineDeriv (t : ℝ) := AffineMap.hasDerivAt_lineMap
      (a := w) (b := u) (x := t)
    have hFeDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt Fe (X t) t := by
      intro t _
      have hg := (hasFDerivAt_kernelGradientVector hr htheta htr (path t)).comp
        t (hlineDeriv t).hasFDerivAt
      have hpj := (pairingCLM e).hasFDerivAt.comp t hg
      simpa [Fe, X, path, h, Function.comp_def, pairingCLM_apply,
        ContinuousLinearMap.toSpanSingleton_apply] using hpj.hasDerivAt
    have hFhDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt Fh (A t) t := by
      intro t _
      have hg := (hasFDerivAt_kernelGradientVector hr htheta htr (path t)).comp
        t (hlineDeriv t).hasFDerivAt
      have hpj := (pairingCLM h).hasFDerivAt.comp t hg
      simpa [Fh, A, path, h, Function.comp_def, pairingCLM_apply,
        ContinuousLinearMap.toSpanSingleton_apply] using hpj.hasDerivAt
    have hXIntegral : (∫ t in (0 : ℝ)..1, X t) = G := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFeDeriv
        (hX.intervalIntegrable _ _)]
      have hePair' : O3.pairing e D = G := by
        rw [O3.pairing_comm]
        exact hePair
      simpa [Fe, path, AffineMap.lineMap_apply, D, O3.pairing,
        Pi.sub_apply, Finset.sum_sub_distrib, mul_sub] using hePair'
    have hAIntegral : (∫ t in (0 : ℝ)..1, A t) =
        O3.pairing D h := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFhDeriv hAInt]
      have hpair : O3.pairing h D = O3.pairing D h := O3.pairing_comm h D
      simpa [Fh, path, AffineMap.lineMap_apply, D, O3.pairing,
        Pi.sub_apply, Finset.sum_sub_distrib, mul_sub] using hpair
    have hjensen := sq_intervalIntegral_le_integral_sq X hX
    rw [hXIntegral] at hjensen
    rw [intervalIntegral.integral_const_mul, hAIntegral] at hintMono
    change G ^ (2 : ℕ) ≤ M * O3.pairing D h
    exact hjensen.trans hintMono
end V7.Stage5AboveTwoLowerS5A2Envelope
