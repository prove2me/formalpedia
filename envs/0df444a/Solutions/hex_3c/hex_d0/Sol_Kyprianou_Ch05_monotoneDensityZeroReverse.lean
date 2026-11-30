-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneDensityZeroReverse
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:48:17.164835+00:00
-- url     : https://prove2.me/submissions/a73ee4a1-d953-436e-9561-cbc86b293bd6

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
import Theorems.hex_4d.hex_05.Thm_Kyprianou_Ch05_regularVariationRatioFromNormalised
import Theorems.hex_95.hex_2f.Thm_Kyprianou_Ch05_densityReciprocalDyadicBound
import Theorems.hex_af.hex_de.Thm_Kyprianou_Ch05_densityIncreasingRatioAtZero
import Theorems.hex_af.hex_c4.Thm_Kyprianou_Ch05_densityPowerEnvelopeIntegrable
import Theorems.hex_b0.hex_e6.Thm_Kyprianou_Ch05_densityIntegralScaleRatio
import Theorems.hex_9f.hex_c6.Thm_Kyprianou_Ch05_densityRatioIntegralLimit
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

/-- Integrate the regularly varying density at zero using a dyadic majorant. -/
theorem solution
    (U : Measure Real) (u L : Real → Real) (rho : Real)
    (hL : SlowlyVaryingAtZero L) (hRho : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun x : Real => ENNReal.ofReal (u x)))
    (hNonnegative : ∀ x : Real, 0 ≤ x → 0 ≤ u x)
    (hMeasurable : Measurable u)
    (hLocallyFinite : ∀ a : Real, U (Icc 0 a) < ⊤)
    (hEventuallyMonotone : UltimatelyMonotoneAtZero u) :
    Tendsto (fun x : Real => u x / (x ^ (rho - 1) * L x / Real.Gamma rho))
      (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) →
    Tendsto (fun x : Real => (cumulativePotential U x).toReal /
      (x ^ rho * L x / Real.Gamma (1 + rho)))
      (nhdsWithin (0 : Real) (Ioi 0)) (nhds 1) := by
  intro h
  let l := nhdsWithin (0 : Real) (Ioi 0)
  have he : ∀ᶠ x : Real in l, 0 < x := self_mem_nhdsWithin
  have hg := Real.Gamma_pos_of_pos hRho
  have hs (a : Real) (ha : 0 < a) : Tendsto (fun x => a*x) l l := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hi : Tendsto (fun x : Real => x) l (nhds 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hi.const_mul a
    · filter_upwards [he] with x hx
      exact mul_pos ha hx
  have hr (y : Real) (hy : 0 < y) :
      Tendsto (fun x => u (x*y)/u x) l (nhds (y^(rho-1))) := by
    simpa only [mul_comm] using
      regularVariationRatioFromNormalised u L (rho-1) (Real.Gamma rho) l hg
        he hL.1 hs (fun a ha => by simpa [Real.rpow_zero] using hL.2 a ha) h y hy
  have hp : ∀ᶠ x in l, 0 < u x := by
    filter_upwards [he,h.eventually (Ioi_mem_nhds (by norm_num : (0:Real)<1))] with x hx hh
    have hd := div_pos (mul_pos (Real.rpow_pos_of_pos hx (rho-1)) (hL.1 x hx)) hg
    exact (div_pos_iff.mp hh).resolve_right (fun hn => hd.not_gt hn.2) |>.1
  let q := max 0 (1-rho/2)
  have hq : 0 ≤ q := le_max_left _ _
  have hq1 : q < 1 := max_lt (by norm_num) (by linarith)
  have hql : 1-rho < q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hlt : (1/2:Real)^(rho-1) < (2:Real)^q := by
    rw [show (1/2:Real) = (2:Real)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hh : ∀ᶠ x in l, u (x/2) ≤ (2:Real)^q*u x := by
    filter_upwards [hp,(hr (1/2) (by norm_num)).eventually (Iio_mem_nhds hlt)] with x hx hh
    exact (div_lt_iff₀ hx).mp (by simpa [div_eq_mul_inv] using hh) |>.le
  obtain ⟨d,hd,hm⟩ := hEventuallyMonotone
  obtain ⟨e,he0,heh⟩ := (nhdsGT_basis_Ioc (0:Real)).eventually_iff.mp hh
  let a := min d e
  have ha : 0 < a := lt_min hd he0
  have hea : ∀ᶠ x in l, x ∈ Ioc 0 a :=
    (nhdsGT_basis_Ioc (0:Real)).mem_iff.mpr ⟨a,ha,subset_rfl⟩
  let B : Real → Real := fun y => 1+(2:Real)^q*y^(-q)
  have hB : IntegrableOn B (Ioc 0 1) :=
    (integrableOn_const (C := (1:Real)) (μ := volume) (s := Ioc 0 1) (by simp) (by simp)).add
      (densityPowerEnvelopeIntegrable q ((2:Real)^q) hq1)
  have hb : ∀ᶠ x in l, ∀ᵐ y ∂volume.restrict (Ioc 0 1), ‖u (x*y)/u x‖ ≤ B y := by
    filter_upwards [hp,hea] with x hx hxa
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hNonnegative _ (mul_pos hxa.1 hy.1).le) hx.le)]
    rcases hm with hm|hm
    · have hle := densityIncreasingRatioAtZero u d x y hxa.1
        (hxa.2.trans (min_le_left _ _)) hy.1 hy.2 hm hx
      exact hle.trans (by dsimp [B]; linarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:Real) ≤ 2) q) (Real.rpow_nonneg hy.1.le (-q))])
    · have hmono : AntitoneOn u (Ioc 0 a) :=
        hm.mono (fun _ hz => ⟨hz.1,hz.2.trans (min_le_left _ _)⟩)
      have hbound := densityReciprocalDyadicBound u a q x y ha hq hxa.1 hxa.2
        hy.1 hy.2 (fun z hz => hNonnegative z hz.le) hmono
        (fun z hz hza => heh ⟨hz,hza.trans (min_le_right _ _)⟩)
      have hle := (div_le_iff₀ hx).2 hbound
      rw [Real.div_rpow (by norm_num) hy.1.le,show (2:Real)^q/y^q = (2:Real)^q*(y^q)⁻¹ by rw [div_eq_mul_inv],← Real.rpow_neg hy.1.le] at hle
      exact hle.trans (by dsimp [B]; linarith)
  have hi := densityRatioIntegralLimit u rho l hMeasurable hRho
    (fun y hy _ => hr y hy) B hB hb
  have hc (x : Real) : (cumulativePotential U x).toReal = ∫ t in Ioc 0 x, u t := by
    unfold cumulativePotential
    rw [hDensity, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
    have hs : Icc (0:Real) x ∩ Ici 0 = Icc 0 x := inter_eq_left.mpr (fun _ hz => hz.1)
    rw [hs, ← restrict_Ioc_eq_restrict_Icc]
    symm
    apply integral_eq_lintegral_of_nonneg_ae
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hNonnegative t ht.1.le
    · exact hMeasurable.aestronglyMeasurable
  have hratio : Tendsto (fun x => (cumulativePotential U x).toReal/(x*u x)) l (nhds (1/rho)) := by
    apply hi.congr'
    filter_upwards [he,hp] with x hx hu
    rw [hc,densityIntegralScaleRatio u x hx hu]
  have hh := (hratio.mul h).const_mul rho
  have hunit : rho * (1/rho*1) = 1 := by field_simp [hRho.ne']
  rw [hunit] at hh
  apply hh.congr'
  filter_upwards [he,hp] with x hx hu
  rw [add_comm 1 rho, Real.Gamma_add_one hRho.ne', Real.rpow_sub hx, Real.rpow_one]
  field_simp [hx.ne',hu.ne',hRho.ne',hg.ne',(hL.1 x hx).ne',
    (Real.rpow_pos_of_pos hx rho).ne']
