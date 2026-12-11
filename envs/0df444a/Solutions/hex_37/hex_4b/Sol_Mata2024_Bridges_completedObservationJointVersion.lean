-- Prove2me | solution 1 for Mata2024.Bridges.completedObservationJointVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:48:41.802701+00:00
-- url     : https://prove2.me/submissions/73057a75-1505-4c23-8cc8-ac350cb20f45

import Theorems.hex_c7.hex_0a.Thm_Mata2024_Bridges_completedObservationRealVersion
import Theorems.hex_5c.hex_6d.Thm_AvramDividend_Classical_dyadic_ceiling_nnreal_tendsto
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω U : Type} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    (P : Measure Ω) (X : Ω → U) (A : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable[(mU.comap X) ⊔ MeasurableSpace.generateFrom
      {S : Set Ω | ∃ N : Set Ω, MeasurableSet[mΩ] N ∧ P N = 0 ∧ S ⊆ N}] (A t))
    (hR : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
    ∃ g : ℝ≥0×U → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, ∀ t, A t ω = g (t,X ω) := by
  let d (k j : ℕ) := (j:ℝ≥0)/(2:ℝ≥0)^k
  let C (k : ℕ) (t : ℝ≥0) := Nat.ceil ((t:ℝ)*(2:ℝ)^k)
  have H (k j : ℕ) := Mata2024.Bridges.completedObservationRealVersion P X (A (d k j)) (hm (d k j))
  choose f hf hEf using H
  let F (k : ℕ) (z : ℝ≥0×U) := f k (C k z.1) z.2
  have hmF (k : ℕ) : Measurable (F k) := by
    have hc : Measurable (C k) := Nat.measurable_ceil.comp (measurable_coe_nnreal_real.mul_const _)
    have hq : Measurable (fun z : ℕ×U => f k z.1 z.2) :=
      measurable_from_prod_countable_right (hf k)
    exact hq.comp ((hc.comp measurable_fst).prodMk measurable_snd)
  let g (z : ℝ≥0×U) := limUnder atTop (fun k => F k z)
  have hmG : Measurable g := (StronglyMeasurable.limUnder (l := atTop)
    (fun k => (hmF k).stronglyMeasurable)).measurable
  refine ⟨g,hmG,?_⟩
  have all : ∀ᵐ ω ∂P, ∀ k j : ℕ, A (d k j) ω = f k j (X ω) :=
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (hEf k))
  filter_upwards [all,hR] with ω he hr
  intro t
  have hge (k : ℕ) : t ≤ d k (C k t) := by
    unfold d C
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_ceil ((t:ℝ)*(2:ℝ)^k)
  have hT : Tendsto (fun k => d k (C k t)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨AvramDividend.Classical.dyadic_ceiling_nnreal_tendsto t,
      Eventually.of_forall hge⟩
  have H := ((hr t).tendsto.comp hT).limUnder_eq
  simpa only [g,F,← he,Function.comp_def] using H.symm
