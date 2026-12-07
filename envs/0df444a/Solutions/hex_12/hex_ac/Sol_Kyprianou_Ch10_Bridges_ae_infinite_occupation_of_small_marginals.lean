-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.ae_infinite_occupation_of_small_marginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:17:04.357231+00:00
-- url     : https://prove2.me/submissions/96d4b41b-df04-4da8-99a7-741be09ea532

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

/-- If the mass is uniformly unlikely to be small, paths with bounded
total occupation are rare on long time windows. -/
private theorem small_population_occupation_window_bound
    {I Ω : Type*} [MeasurableSpace I] [MeasurableSpace Ω]
    (M : Measure I) (Q : Measure Ω) [SFinite M] [SFinite Q]
    (f : I × Ω → ℝ≥0∞) (hf : Measurable f)
    (B : Set Ω) (hB : MeasurableSet B) (ε δ K : ℝ≥0∞)
    (hε : ε ≠ 0) (hε' : ε ≠ ⊤)
    (hSmall : ∀ t, Q {w | f (t,w) ≤ ε} ≤ δ)
    (hInt : ∀ w ∈ B, (∫⁻ t, f (t,w) ∂M) ≤ K) :
    M univ * Q B ≤ δ * M univ + (K / ε) * Q B := by
  let L := {p : I × Ω | p.2 ∈ B ∧ f p ≤ ε}
  let H := {p : I × Ω | p.2 ∈ B ∧ ε < f p}
  have hLm : MeasurableSet L := (measurable_snd hB).inter (measurableSet_le hf measurable_const)
  have hHm : MeasurableSet H := (measurable_snd hB).inter (measurableSet_lt measurable_const hf)
  have hU : L ∪ H = univ ×ˢ B := by
    ext p
    simp only [L,H,mem_union,mem_prod,mem_univ,true_and,mem_ofPred_eq,←and_or_left,le_or_gt, and_true]
  have hL : (M.prod Q) L ≤ δ * M univ := by
    rw [Measure.prod_apply hLm, ← lintegral_const]
    exact lintegral_mono fun t => (measure_mono (fun w hw => hw.2)).trans (hSmall t)
  have hH : (M.prod Q) H ≤ (K / ε) * Q B := by
    rw [Measure.prod_apply_symm hHm, ← Measure.restrict_apply_univ (μ := Q) B, ← lintegral_const, ← lintegral_indicator hB]
    apply lintegral_mono
    intro w
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      have hm : Measurable (fun t => f (t,w)) := hf.comp (measurable_id.prodMk measurable_const)
      apply le_trans (measure_mono (fun t ht => ht.2.le))
      exact (meas_ge_le_lintegral_div hm.aemeasurable hε hε').trans
        (ENNReal.div_le_div_right (hInt w hw) _)
    · rw [indicator_of_notMem hw]
      have hh : {t : I | (t,w) ∈ H} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun _ ht => hw ht.1)
      change M {t : I | (t,w) ∈ H} ≤ 0
      rw [hh, measure_empty]
  rw [← Measure.prod_prod, ← hU]
  exact (measure_union_le L H).trans (add_le_add hL hH)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (f : ℝ × Ω → ℝ≥0∞) (hf : Measurable f)
    (x : ℝ) (hx : 0 < x)
    (hSmall : ∀ (t ε : ℝ), 0 ≤ t → 0 < ε →
      Q {w | f (t,w) ≤ ENNReal.ofReal ε} ≤ ENNReal.ofReal (ε/x)) :
    ∀ᵐ w ∂Q, (∫⁻ t in Ici (0 : ℝ), f (t,w)) = ⊤ := by
  let I := Ici (0 : ℝ)
  let g := fun w => ∫⁻ t in I, f (t,w)
  have hg : Measurable g := hf.lintegral_prod_left'
  let B := fun n : ℕ => {w | g w ≤ (n : ℝ≥0∞)}
  have hm (n : ℕ) : MeasurableSet (B n) := measurableSet_le hg measurable_const
  have hNull (n : ℕ) : Q (B n) = 0 := by
    by_contra hneq
    let p := (Q (B n)).toReal
    have hp : 0 < p := ENNReal.toReal_pos hneq (measure_ne_top _ _)
    let e := x*p/2
    have he : 0 < e := half_pos (mul_pos hx hp)
    have hδ : e/x = p/2 := by dsimp [e]; field_simp [hx.ne']
    obtain ⟨k,hk⟩ := exists_nat_gt ((n : ℝ) / e * p / (p/2))
    let M := (volume : Measure ℝ).restrict (Icc (0 : ℝ) (k : ℝ))
    have hML : M univ = (k : ℝ≥0∞) := by
      simp [M, Measure.restrict_apply_univ, Real.volume_Icc]
    have hI (w : Ω) (hw : w ∈ B n) : (∫⁻ t, f (t,w) ∂M) ≤ (n : ℝ≥0∞) :=
      (lintegral_mono_set (fun _ (ht : _ ∈ Icc (0 : ℝ) (k : ℝ)) => ht.1)).trans hw
    -- A restriction to the positive window eliminates the need for bounds at negative times.
    have hS (t : ℝ) : Q {w | (if 0 ≤ t then f (t,w) else ⊤) ≤ ENNReal.ofReal e} ≤
        ENNReal.ofReal (e/x) := by
      by_cases ht : 0 ≤ t
      · simpa only [if_pos ht] using hSmall t e ht he
      · simp [ht, ENNReal.ofReal_ne_top]
    let F := fun p : ℝ × Ω => if 0 ≤ p.1 then f p else ⊤
    have hF : Measurable F := Measurable.ite (measurableSet_le measurable_const measurable_fst)
      hf measurable_const
    have hIf (w : Ω) (hw : w ∈ B n) : (∫⁻ t, F (t,w) ∂M) ≤ (n : ℝ≥0∞) := by
      have hA : ∀ᵐ t ∂M, t ∈ Icc (0 : ℝ) (k : ℝ) := ae_restrict_mem measurableSet_Icc
      have hEq : (∫⁻ t, F (t,w) ∂M) = (∫⁻ t, f (t,w) ∂M) := by
        apply lintegral_congr_ae
        filter_upwards [hA] with t ht
        simp only [F, if_pos ht.1]
      exact hEq ▸ hI w hw
    have H := small_population_occupation_window_bound M Q F hF (B n) (hm n)
      (ENNReal.ofReal e) (ENNReal.ofReal (e/x)) n (by simp [he]) ENNReal.ofReal_ne_top hS hIf
    rw [hML] at H
    have hfinL : ENNReal.ofReal (e/x) * (k : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top k)
    have hfinR : (n : ℝ≥0∞) / ENNReal.ofReal e * Q (B n) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.div_ne_top (ENNReal.natCast_ne_top n) (by simp [he]))
        (measure_ne_top _ _)
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinL,hfinR⟩) H
    rw [ENNReal.toReal_add hfinL hfinR] at hr
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (div_nonneg he.le hx.le), ENNReal.toReal_ofReal he.le] at hr
    change (k : ℝ) * p ≤ e/x * k + (n : ℝ)/e*p at hr
    rw [hδ] at hr
    have hc := (div_lt_iff₀ (half_pos hp)).mp hk
    nlinarith
  rw [ae_iff]
  have hu : {w | ¬ g w = ⊤} = ⋃ n, B n := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, B]
    constructor
    · intro h
      obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt h
      exact ⟨n,hn.le⟩
    · rintro ⟨n,hn⟩
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hn
  rw [hu, measure_iUnion_null_iff]
  exact hNull
