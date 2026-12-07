-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:18:03.678286+00:00
-- url     : https://prove2.me/submissions/5876da5e-e932-49bf-a4d7-badddb318d7e

import Theorems.hex_ee.hex_28.Thm_Kyprianou_Ch10_LampertiRepair_raw_strict_negative_passage_from_encoded_rational_observer
import Theorems.hex_4a.hex_33.Thm_Kyprianou_Ch10_Bridges_inverse_cutoff_measurable_of_measurable_past_clock
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (X : Time → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (kill : Ω → Mass) (hk : Measurable kill) (t : Time) :
    Measurable (fun w =>
      let θ := Clock.inverse (Clock.reciprocal X w) (t : Mass)
      let τ := Levy.firstStrictNegative X w
      if kill w ≠ ⊤ ∧ kill w ≤ θ then (⊤ : Mass)
      else if τ ≠ ⊤ ∧ τ ≤ θ then 0
      else if θ = ⊤ then ⊤
      else ENNReal.ofReal (X θ.toNNReal w)) := by
  let A (w : Ω) := Clock.reciprocal X w
  let θ (w : Ω) := Clock.inverse (A w) (t : Mass)
  let τ := Levy.firstStrictNegative X
  have hJoint : Measurable (fun p : Time × Ω => X p.1 p.2) := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X hX hR
  have hRec : Measurable Clock.positiveReciprocal := by
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (measurable_inv : Measurable (fun r : ℝ => r⁻¹)).ennreal_ofReal
  have hAm (r : Time) : Measurable (fun w => A w r) := by
    change Measurable (fun w => ∫⁻ s in Icc (0 : ℝ) (r : ℝ),
      Clock.positiveReciprocal (X (Real.toNNReal s) w) ∂(volume : Measure ℝ))
    have hj : Measurable (fun p : Ω × ℝ => Clock.positiveReciprocal (X (Real.toNNReal p.2) p.1)) :=
      hRec.comp (hJoint.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst))
    exact hj.lintegral_prod_right'
  have hMo (w : Ω) : Monotone (A w) := by
    intro a b hab
    exact lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast hab))
  have hθAt (r : Time) : MeasurableSet {w | θ w < (r : Mass)} :=
    Kyprianou.Ch10.Bridges.inverse_cutoff_measurable_of_measurable_past_clock (fun _ => m) A hMo (fun _ r _ => hAm r) (t : Mass) r
  have hθ : Measurable θ := by
    apply measurable_of_Iio
    intro v
    change MeasurableSet {w | θ w < v}
    by_cases hv : v = ⊤
    · subst v
      have hh : {w | θ w < ⊤} = ⋃ n : ℕ, {w | θ w < ((n : Time) : Mass)} := by
        ext w
        constructor
        · intro hw
          obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt (show θ w < ⊤ from hw))
          exact mem_iUnion.mpr ⟨n,show θ w < ((n : Time) : Mass) by simpa using hn⟩
        · intro hw
          obtain ⟨n,hn⟩ := mem_iUnion.mp hw
          exact (show θ w < ((n : Time) : Mass) from hn).trans ENNReal.coe_lt_top
      rw [hh]
      exact MeasurableSet.iUnion (fun n => hθAt (n : Time))
    · have h := hθAt v.toNNReal
      rwa [ENNReal.coe_toNNReal hv] at h
  have hτ : Measurable τ := Kyprianou.Ch10.LampertiRepair.raw_strict_negative_passage_from_encoded_rational_observer X hX hR
  have hnK : MeasurableSet {w | kill w ≠ ⊤ ∧ kill w ≤ θ w} :=
    ((measurableSet_singleton (⊤ : Mass)).preimage hk).compl.inter (measurableSet_le hk hθ)
  have hnτ : MeasurableSet {w | τ w ≠ ⊤ ∧ τ w ≤ θ w} :=
    ((measurableSet_singleton (⊤ : Mass)).preimage hτ).compl.inter (measurableSet_le hτ hθ)
  exact Measurable.ite hnK measurable_const <|
    Measurable.ite hnτ measurable_const <|
      Measurable.ite ((measurableSet_singleton (⊤ : Mass)).preimage hθ) measurable_const <|
        (hJoint.comp ((ENNReal.measurable_toNNReal.comp hθ).prodMk measurable_id)).ennreal_ofReal
