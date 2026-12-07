-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_cumulant_initial_generator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:45:14.354224+00:00
-- url     : https://prove2.me/submissions/3e396a92-2c72-4e39-a4c4-522ebd8ccb88

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_df.Thm_Kyprianou_Ch10_Grey_concave_average_on_positive
import Theorems.hex_84.hex_76.Thm_Kyprianou_Ch10_Grey_actual_cumulant_concave
import Theorems.hex_63.hex_0a.Thm_Kyprianou_Ch10_Grey_actual_cumulant_average_positive_derivative
import Theorems.hex_2a.hex_88.Thm_Kyprianou_Ch10_Grey_positive_concave_derivative_has_origin_reciprocal_limit
import Theorems.hex_63.hex_03.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_time_ode
import Theorems.hex_06.hex_43.Thm_Kyprianou_Ch10_Grey_zero_parameter_initial_time_derivative
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u)
    (hmass : ∀ t, 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤})
    (hTime : ∀ q > 0, Continuous (fun s : ℝ => (u s.toNNReal q : ℝ)))
    (hSpace : ∀ t, Continuous (u t))
    (hStrict : ∀ t, StrictMono (u t))
    (hS : ∀ s t θ, u (s + t) θ = u s (u t θ))
    (h0 : ∀ q, u 0 q = q) :
    ∃ G : ℝ → ℝ, 0 ≤ G 0 ∧ Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (G 0)) ∧
      (∀ q : ℝ, 0 ≤ q → HasDerivWithinAt (fun t : ℝ => (u t.toNNReal q.toNNReal : ℝ))
        (G q) (Ici 0) 0) ∧
      (∀ q : ℝ, 0 < q → ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s : ℝ => (u s.toNNReal q.toNNReal : ℝ))
        (G (u t.toNNReal q.toNNReal : ℝ)) (Ici 0) t) := by
  let F (q s : ℝ) : ℝ := u s.toNNReal q.toNNReal
  let V := fun q : ℝ => ∫ s in (0:ℝ)..1, F q s
  let W := fun q : ℝ => (u 1 q.toNNReal : ℝ) - q
  have hVC : ConcaveOn ℝ (Ioi 0) V :=
    Kyprianou.Ch10.Grey.concave_average_on_positive F (fun q hq => hTime _ (Real.toNNReal_pos.mpr hq))
      (fun s _ => (Kyprianou.Ch10.Grey.actual_cumulant_concave Y u hu s.toNNReal).subset
        Ioi_subset_Ici_self (convex_Ioi _))
  have hV := Kyprianou.Ch10.Grey.actual_cumulant_average_positive_derivative Y u hu hmass hTime
    (fun t => (hStrict t).monotone)
  obtain ⟨r,hr,hLim⟩ := Kyprianou.Ch10.Grey.positive_concave_derivative_has_origin_reciprocal_limit V hVC hV
  let G := fun q : ℝ => W q * (if q = 0 then r else (deriv V q)⁻¹)
  have hW : Continuous W :=
    (NNReal.continuous_coe.comp ((hSpace 1).comp continuous_real_toNNReal)).sub continuous_id
  have hG : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 (G 0)) := by
    have hh : Tendsto (fun q => W q * (deriv V q)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 (W 0 * r)) :=
      (hW.continuousAt.continuousWithinAt.tendsto).mul hLim
    have he : G 0 = W 0 * r := by simp [G]
    rw [he]
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with q hq
    have hq' : 0 < q := hq
    simp [G, hq'.ne']
  have hPos (q : ℝ) (hq : 0 < q) (t : ℝ) : 0 < F q t := by
    exact_mod_cast (zero_le : 0 ≤ u t.toNNReal 0).trans_lt (hStrict t.toNNReal (Real.toNNReal_pos.mpr hq))
  have hO (q : ℝ) (hq : 0 < q) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => F q s) (G (F q t)) (Ici 0) t := by
    have hp := hPos q hq t
    simpa only [F, G, W, hp.ne', if_false, Real.toNNReal_coe, ← div_eq_mul_inv] using
      Kyprianou.Ch10.Grey.actual_cumulant_positive_time_ode Y u hu hmass hTime (fun t => (hStrict t).monotone)
        hS q.toNNReal (Real.toNNReal_pos.mpr hq) t ht
  have hI (q : ℝ) (hq : 0 ≤ q) : F q 0 = q := by
    simp [F, h0, Real.coe_toNNReal _ hq]
  have hZ := Kyprianou.Ch10.Grey.zero_parameter_initial_time_derivative (fun t q => F q t) G hI
      (fun q hq => hTime _ (Real.toNNReal_pos.mpr hq))
      (fun t _ => (NNReal.continuous_coe.comp ((hSpace t.toNNReal).comp
        continuous_real_toNNReal)).continuousWithinAt)
      (fun t _ _ _ _ _ h => NNReal.coe_le_coe.mpr ((hStrict t.toNNReal).monotone (Real.toNNReal_mono h)))
      (fun q hq t _ => hPos q hq t) hO hG
  refine ⟨G, ?_, hG, ?_, hO⟩
  · have hh : 0 ≤ W 0 := by simp [W]
    simpa [G] using mul_nonneg hh hr
  · intro q hq
    rcases hq.eq_or_lt with hq0 | hq
    · subst q
      exact hZ
    · simpa only [hI q hq.le] using hO q hq 0 le_rfl
