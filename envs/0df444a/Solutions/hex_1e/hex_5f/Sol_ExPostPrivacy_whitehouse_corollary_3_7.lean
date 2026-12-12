-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_corollary_3_7
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:29:05.900267+00:00
-- url     : https://prove2.me/submissions/6203d939-a958-46e1-83c0-d50ca5b1b57e

import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private theorem sample_meas {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    {B : ℝ≥0 → Ω → Vec d} {μ : Measure Ω} (hB : VectorBM B μ) (T : Clock d)
    (a : Vec d) : Measurable (sample T B a) := by
  have aux : ∀ n, Measurable (fun w => collected T (fun t => a + B t w) n) := by
    intro n
    induction n with
    | zero => simp [collected, measurable_const]
    | succ n ih =>
      let C := fun w => collected T (fun t => a + B t w) n
      have hZ : Measurable (fun w => a + B (T.time n (C w)) w) :=
        measurable_const.add (hB.2.1.comp (((T.meas n).comp ih).prodMk measurable_id))
      apply measurable_pi_lambda
      intro i
      by_cases h : i = n
      · subst i
        simpa only [collected, Function.update_self] using hZ
      · simp only [collected, Function.update_of_ne h]
        exact (measurable_pi_apply i).comp ih
  exact measurable_pi_lambda _ (fun n => (measurable_pi_apply n).comp (aux (n+1)))
private theorem rn_slice {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {A : Set Y} (hA : MeasurableSet A) :
    ∀ᵐ y ∂P, y ∈ A → Q.rnDeriv P y = (Q.restrict A).rnDeriv (P.restrict A) y := by
  have hp : P.restrict A ≪ Q + P :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_le_self.trans (by intro A; rw [Measure.add_apply]; exact le_add_self))
  have hq : Q.restrict A ≪ Q + P :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_le_self.trans (by intro A; rw [Measure.add_apply]; exact le_self_add))
  apply (ae_restrict_iff' hA).mp
  filter_upwards [ae_restrict_of_ae (Q.rnDeriv_eq_div_rnDeriv_add P),
    Measure.rnDeriv_eq_div hq hp, hp.ae_le (Measure.rnDeriv_restrict Q (Q+P) hA),
    hp.ae_le (Measure.rnDeriv_restrict P (Q+P) hA), ae_restrict_mem hA]
    with y hr hr' hu hv hy
  simp only [hr, hr', hu, hv, Set.indicator_of_mem hy]

private theorem mc {d : ℕ} (n : ℕ) : Measurable (clip (Y := Vec d) n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (min i n))

private theorem mo {d : ℕ} (s : Stop d) : Measurable s.observe := by
  have h : Measurable (fun p : ℕ × Trace d => clip p.1 p.2) :=
    measurable_from_prod_countable_right (fun n => mc n)
  exact s.meas.prodMk (h.comp (s.meas.prodMk measurable_id))

private theorem tag_rn {d : ℕ} (n : ℕ) (P Q : Measure (Trace d))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∀ᵐ w ∂P, (Q.map (fun w => (n, clip n w))).rnDeriv
      (P.map (fun w => (n, clip n w))) (n, clip n w) =
      (Q.map (clip n)).rnDeriv (P.map (clip n)) (clip n w) := by
  have ht : MeasurableEmbedding (Prod.mk n : Trace d → Report d) :=
    measurableEmbedding_prodMk_left n
  have h := ht.rnDeriv_map (Q.map (clip n)) (P.map (clip n))
  rw [Measure.map_map ht.measurable (mc n), Measure.map_map ht.measurable (mc n)] at h
  exact ae_of_ae_map (mc n).aemeasurable h

private theorem stop_rn {d : ℕ} (s : Stop d) (P Q : Measure (Trace d))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ∀ᵐ w ∂P, (Q.map s.observe).rnDeriv (P.map s.observe) (s.observe w) =
      (Q.map (clip (s.index w))).rnDeriv (P.map (clip (s.index w))) (clip (s.index w) w) := by
  suffices h : ∀ n : ℕ, ∀ᵐ w ∂P, s.index w = n →
      (Q.map s.observe).rnDeriv (P.map s.observe) (s.observe w) =
      (Q.map (clip n)).rnDeriv (P.map (clip n)) (clip n w) by
    filter_upwards [ae_all_iff.mpr h] with w hw using hw _ rfl
  intro n
  let A := {y : Report d | y.1 = n ∧ s.index y.2 = n}
  let tag := fun w : Trace d => (n, clip n w)
  have ht : Measurable tag := measurable_const.prodMk (mc n)
  have ha : MeasurableSet A :=
    (measurable_fst (measurableSet_singleton n)).inter
      ((s.meas.comp measurable_snd) (measurableSet_singleton n))
  have hi (w : Trace d) : s.index w = n ↔ s.index (clip n w) = n :=
    s.causal w (clip n w) n (by funext i; simp [clip])
  have hy (w : Trace d) (hw : s.index w = n) : s.observe w = tag w := by
    simp only [Stop.observe, tag, hw]
  have hh : s.observe ⁻¹' A = {w | s.index w = n} := by
    ext w
    exact ⟨fun h => h.1, fun h => by rw [Set.mem_preimage, hy w h]; exact ⟨rfl,(hi w).mp h⟩⟩
  have hh' : tag ⁻¹' A = {w | s.index w = n} := by
    ext w
    exact ⟨fun h => (hi w).mpr h.2, fun h => ⟨rfl,(hi w).mp h⟩⟩
  have he (R : Measure (Trace d)) :
      (R.map s.observe).restrict A = (R.map tag).restrict A := by
    rw [Measure.restrict_map (mo s) ha, Measure.restrict_map ht ha, hh, hh']
    exact Measure.map_congr ((ae_restrict_mem (s.meas (measurableSet_singleton n))).mono hy)
  filter_upwards [ae_of_ae_map (mo s).aemeasurable (rn_slice (P.map s.observe) (Q.map s.observe) ha),
    ae_of_ae_map ht.aemeasurable (rn_slice (P.map tag) (Q.map tag) ha), tag_rn n P Q]
    with w h1 h2 h3 hw
  have hmem : tag w ∈ A := ⟨rfl,(hi w).mp hw⟩
  rw [hy w hw] at h1 ⊢
  rw [h1 hmem, he P, he Q, ← h2 hmem]
  exact h3



theorem solution {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Vec d) (μ : Measure Ω) (hB : VectorBM B μ) (T : Clock d)
    (s : Stop d) (ψ : ℝ → ℝ) (hψ : Measurable ψ) (hp : ∀ t, 0 < t → 0 ≤ ψ t)
    (β : ℝ) (hb : 0 ≤ β) {X : Type} (adj : X → X → Prop) (f : X → Vec d)
    (h : ∀ x x', adj x x' →
      Boundary T (sequenceLaw T B μ (f x)) (sequenceLaw T B μ (f x')) ψ β) :
    let M := fun x => stopped T B μ s (f x)
    (∀ x x', adj x x' → M x {y | (M x').rnDeriv (M x) y ≤
      ENNReal.ofReal (Real.exp (-ψ (whenSeen T y)))} ≤ ENNReal.ofReal β) ∧
    Certified adj M (fun y => ψ (whenSeen T y)) β ∧
    ∀ E : ℕ → Trace d → ℝ, (∀ n, Measurable (E n)) →
      (∀ n y, ψ (T.time n y) ≤ E n y) → Certified adj M (fun y => E y.1 y.2) β := by

  have : IsProbabilityMeasure μ := hB.1
  let L := fun x => sequenceLaw T B μ (f x)
  have hL (x : X) : IsProbabilityMeasure (L x) :=
    Measure.isProbabilityMeasure_map (sample_meas hB T (f x)).aemeasurable
  let M := fun x => stopped T B μ s (f x)
  let e := fun y : Report d => ψ (whenSeen T y)
  have hM (x : X) : IsProbabilityMeasure (M x) :=
    Measure.isProbabilityMeasure_map (mo s).aemeasurable
  have he : Measurable e := hψ.comp <| Measurable.coe_nnreal_real
    (measurable_from_prod_countable_right (fun i => T.meas i))
  have hep : ∀ y, 0 ≤ e y := fun y => hp _ (NNReal.coe_pos.mpr (T.pos _ _))
  have hweak (x x' : X) (hx : adj x x') :
      M x {y | (M x').rnDeriv (M x) y ≤ ENNReal.ofReal (Real.exp (-e y))}
        ≤ ENNReal.ofReal β := by
    have hsys : MeasurableSet {y | (M x').rnDeriv (M x) y ≤ ENNReal.ofReal (Real.exp (-e y))} :=
      measurableSet_le (Measure.measurable_rnDeriv _ _) he.neg.exp.ennreal_ofReal
    change (L x).map s.observe {y | (M x').rnDeriv (M x) y ≤ ENNReal.ofReal (Real.exp (-e y))} ≤ ENNReal.ofReal β
    rw [Measure.map_apply (mo s) hsys]
    refine (measure_mono_ae ?_).trans (h x x' hx)
    filter_upwards [stop_rn s (L x) (L x')] with w hw hf
    refine ⟨s.index w, ?_⟩
    change (M x').rnDeriv (M x) (s.observe w) ≤
      ENNReal.ofReal (Real.exp (-ψ (T.time (s.index w) (clip (s.index w) w)))) at hf
    have ht : T.time (s.index w) (clip (s.index w) w) = T.time (s.index w) w :=
      T.past _ _ _ fun i hi => by simp [clip, min_eq_left hi.le]
    rw [ht] at hf
    exact hw.symm.trans_le hf
  have cert (E : Report d → ℝ) (hE : Measurable E) (hdom : ∀ y, e y ≤ E y) :
      Certified adj M E β := by
    refine ⟨hM,hE,fun y => (hep y).trans (hdom y),hb,?_⟩
    intro x x' hx
    refine (measure_mono ?_).trans (hweak x x' hx)
    intro y hy
    exact (le_of_lt hy).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (neg_le_neg (hdom y))))
  exact ⟨hweak, cert e he (fun _ => le_rfl), fun E hE hdom =>
    cert _ (measurable_from_prod_countable_right hE) (fun y => hdom _ _)⟩
