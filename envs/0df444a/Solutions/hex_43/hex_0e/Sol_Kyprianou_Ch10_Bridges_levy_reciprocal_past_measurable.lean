-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.levy_reciprocal_past_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:18:18.787483+00:00
-- url     : https://prove2.me/submissions/2584a90c-35e0-4d24-bdfa-3c5bbd548503

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Theorems.hex_c2.hex_45.Thm_AvramDividend_Classical_dyadic_ceiling_time_ge_nnreal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option maxHeartbeats 550000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

private theorem reciprocal_integral_of_measurable_prefix
    {Ω : Type*} [MeasurableSpace Ω] (f : Time → Ω → ℝ)
    (r s : Time) (hs : s ≤ r) (hM : ∀ t, t ≤ r → Measurable (f t))
    (hRc : ∀ w t, Tendsto (fun a => f a w) (nhdsWithin t (Ici t)) (nhds (f t w))) :
    Measurable (fun w => Clock.reciprocal f w s) := by
  let J (n : ℕ) (t : Time) : ℕ := Nat.ceil ((t : ℝ) * (2 : ℝ)^n)
  let d (n k : ℕ) : Time := (k : Time) / (2 : Time)^n
  let F (n : ℕ) (p : Time × Ω) := f (min (d n (J n p.1)) r) p.2
  have hF (n : ℕ) : Measurable (F n) := by
    have hJ : Measurable (fun p : Time × Ω => J n p.1) :=
      Nat.measurable_ceil.comp ((NNReal.continuous_coe.measurable.comp measurable_fst).mul_const _)
    have hD : Measurable (fun p : ℕ × Ω => f (min (d n p.1) r) p.2) :=
      measurable_from_prod_countable_right (fun k => by
        change Measurable (f (min (d n k) r))
        exact hM (min (d n k) r) (min_le_right _ _))
    have hPair : Measurable (fun p : Time × Ω => (J n p.1,p.2)) :=
      hJ.prodMk measurable_snd
    change Measurable ((fun p : ℕ × Ω => f (min (d n p.1) r) p.2) ∘
      (fun p : Time × Ω => (J n p.1,p.2)))
    exact hD.comp hPair
  have hLim (p : Time × Ω) : Tendsto (fun n => F n p) atTop (nhds (f (min p.1 r) p.2)) := by
    have hd : Tendsto (fun n => d n (J n p.1)) atTop (nhds p.1) :=
      AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto p.1
    have hge (n : ℕ) : p.1 ≤ d n (J n p.1) :=
      AvramDividend.Classical.dyadic_ceiling_time_ge_nnreal p.1 n
    have hm : Tendsto (fun n => min (d n (J n p.1)) r) atTop (nhdsWithin (min p.1 r) (Ici (min p.1 r))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hd.min tendsto_const_nhds,
        Eventually.of_forall (fun n => min_le_min_right r (hge n))⟩
    exact (hRc p.2 (min p.1 r)).comp hm
  have hj : Measurable (fun p : Time × Ω => f (min p.1 r) p.2) :=
    measurable_of_tendsto_metrizable hF (tendsto_pi_nhds.2 hLim)
  have hR : Measurable Clock.positiveReciprocal := by
    unfold Clock.positiveReciprocal
    exact Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp measurable_inv)
      measurable_const
  have hj' : Measurable (fun p : ℝ × Ω =>
      Clock.positiveReciprocal (f (min (Real.toNNReal p.1) r) p.2)) :=
    hR.comp (hj.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  have hI : Measurable (fun w => ∫⁻ a in Icc (0 : ℝ) (s : ℝ),
      Clock.positiveReciprocal (f (min (Real.toNNReal a) r) w)) :=
    hj'.lintegral_prod_left'
  convert hI using 1
  funext w
  apply setLIntegral_congr_fun measurableSet_Icc
  intro a ha
  have ha' : a.toNNReal ≤ r := (Real.toNNReal_le_iff_le_coe.mpr ha.2).trans hs
  change Clock.positiveReciprocal (f a.toNNReal w) = Clock.positiveReciprocal (f (min a.toNNReal r) w)
  rw [min_eq_left ha']

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (r s : Time) (hs : s ≤ r) :
    @Measurable Ω Mass (levyNaturalPast X r) inferInstance
      (fun w => Clock.reciprocal X.path w s) := by
  exact @reciprocal_integral_of_measurable_prefix Ω (levyNaturalPast X r)
    X.path r s hs (fun t ht =>
      (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.2 t r ht) hX.1
