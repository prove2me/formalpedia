-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.noZeroBeforeStrictRuinOfShiftedInfimumNull
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:47:21.277251+00:00
-- url     : https://prove2.me/submissions/ba1ef78c-0f59-4009-9700-782d803ccdd3

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The negative running infimum over an independently randomized
    horizon excludes exact zero visits before strict ruin. The required
    product-null events are the shifted infimum coinciding with the
    negative of a strictly positive current reserve. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (μ : Measure ℝ) [SFinite μ]
    (hμ : ∀ a b : ℝ, 0 < a → a < b → 0 < μ (Ioo a b))
    (X : ℝ≥0 → Ω → ℝ) (δ : ℕ → ℝ≥0)
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hInitial : ∀ᵐ w ∂P, ∃ e : ℝ≥0, 0 < e ∧
      ∀ t : ℝ≥0, 0 < t → t < e → 0 < X t w) :
    let τ : Ω → WithTop ℝ≥0 := fun w =>
      sInf {t | ∃ u : ℝ≥0, 0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X u w < 0}
    let B : ℕ → Set (Ω × ℝ) := fun n =>
      {p | 0 < X (δ n) p.1 ∧
        sInf {y : ℝ | ∃ u : ℝ≥0, u ≤ p.2.toNNReal ∧
          y = X (δ n + u) p.1 - X (δ n) p.1} = -X (δ n) p.1}
    (∀ n, MeasurableSet (B n)) →
    (∀ n, (P.prod μ) (B n) = 0) →
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X t w = 0 → τ w ≤ (t : WithTop ℝ≥0) := by
  classical
  intro τ B hB hb
  have hsection : ∀ᵐ w ∂P, ∀ n, μ {v : ℝ | (w,v) ∈ B n} = 0 :=
    ae_all_iff.mpr (fun n => (Measure.measure_prod_null (hB n)).mp (hb n))
  filter_upwards [hInitial, hsection] with w hw hSec
  intro t ht hzero
  by_contra! hτ
  obtain ⟨e, he, hPositive⟩ := hw
  obtain ⟨n, hn⟩ := (hδ.eventually (Iio_mem_nhds (lt_min he ht))).exists
  have hn' : δ n < e ∧ δ n < t := lt_min_iff.mp (show δ n < min e t from hn)
  have hδX : 0 < X (δ n) w := hPositive _ (hδpos n) hn'.1
  have hNext : ∃ v : ℝ≥0, t < v ∧ (v : WithTop ℝ≥0) < τ w := by
    rcases eq_or_ne (τ w) ⊤ with h | h
    · exact ⟨t+1, lt_add_of_pos_right _ zero_lt_one,
        h ▸ WithTop.coe_lt_top _⟩
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
      have htr : t < r := WithTop.coe_lt_coe.mp (hτ.trans_eq hr.symm)
      obtain ⟨v,hv,hvr⟩ := exists_between htr
      exact ⟨v,hv,(WithTop.coe_lt_coe.mpr hvr).trans_eq hr⟩
  obtain ⟨v,htv,hvτ⟩ := hNext
  have hNonneg (s : ℝ≥0) (hs0 : 0 < s) (hsτ : (s : WithTop ℝ≥0) < τ w) :
      0 ≤ X s w := by
    by_contra! hs
    have h : τ w ≤ (s : WithTop ℝ≥0) :=
      sInf_le (show (s : WithTop ℝ≥0) ∈ {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
        0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X u w < 0} from ⟨s,hs0,rfl,hs⟩)
    exact (not_le.mpr hsτ) h
  let a : ℝ := (t : ℝ) - (δ n : ℝ)
  let b : ℝ := (v : ℝ) - (δ n : ℝ)
  have ha : 0 < a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hn'.2)
  have hab : a < b := sub_lt_sub_right (NNReal.coe_lt_coe.mpr htv) _
  have hsub : Ioo a b ⊆ {z : ℝ | (w,z) ∈ B n} := by
    intro z hz
    have hz0 : 0 ≤ z := (ha.trans hz.1).le
    let s := z.toNNReal
    have hsco : (s : ℝ) = z := Real.coe_toNNReal _ hz0
    have hts : t ≤ δ n + s := by
      have hz' : (t : ℝ) - (δ n : ℝ) < z := hz.1
      have hc : (t : ℝ) ≤ (δ n : ℝ) + (s : ℝ) := by rw [hsco]; linarith
      exact_mod_cast hc
    have hsv : δ n + s < v := by
      have hz' : z < (v : ℝ) - (δ n : ℝ) := hz.2
      have hc : (δ n : ℝ) + (s : ℝ) < (v : ℝ) := by rw [hsco]; linarith
      exact_mod_cast hc
    let A : Set ℝ := {y | ∃ u : ℝ≥0, u ≤ s ∧
      y = X (δ n + u) w - X (δ n) w}
    change 0 < X (δ n) w ∧ sInf A = -X (δ n) w
    have hLower : ∀ y ∈ A, -X (δ n) w ≤ y := by
      rintro y ⟨u, hu, rfl⟩
      have hdu : δ n + u < v := (add_le_add_right hu _).trans_lt hsv
      have had := hNonneg (δ n + u)
        ((hδpos n).trans_le (le_add_of_nonneg_right zero_le))
        ((WithTop.coe_lt_coe.mpr hdu).trans hvτ)
      linarith
    have hMem : -X (δ n) w ∈ A := by
      use t - δ n
      refine ⟨(tsub_le_iff_right).2 (by simpa [add_comm] using hts), ?_⟩
      rw [add_tsub_cancel_of_le hn'.2.le, hzero, zero_sub]
    exact ⟨hδX, le_antisymm (csInf_le ⟨_, hLower⟩ hMem)
      (le_csInf ⟨_, hMem⟩ hLower)⟩
  exact (ne_of_gt (hμ a b ha hab)) (measure_mono_null hsub (hSec n))
