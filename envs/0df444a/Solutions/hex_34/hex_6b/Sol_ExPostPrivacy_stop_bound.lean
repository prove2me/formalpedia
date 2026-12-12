-- Prove2me | solution 1 for ExPostPrivacy.stop_bound
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:28:57.960507+00:00
-- url     : https://prove2.me/submissions/a1972cef-b44c-4133-bfce-e5934b9c5ddd

import Definitions.hex_8d.hex_64.Def_ExPostPrivacy_Refinement

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

open ExPostPrivacy
private theorem rn_slice {Y : Type} [MeasurableSpace Y] (P Q : Measure Y)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {A : Set Y} (hA : MeasurableSet A) :
    ∀ᵐ y ∂P, y ∈ A → Q.rnDeriv P y = (Q.restrict A).rnDeriv (P.restrict A) y := by
  have hp : P.restrict A ≪ Q + P :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_le_self.trans (fun A => by simp))
  have hq : Q.restrict A ≪ Q + P :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_le_self.trans (fun A => by simp))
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


theorem solution {X : Type} {d : ℕ} (adj : X → X → Prop) (M : X → Measure (Trace d))
    (e : ℕ → ℝ) (δ : ℝ) (hm : PrefixBound adj M e δ) (s : Stop d) :
    Certified adj (fun x => (M x).map s.observe) (fun y => e y.1) δ := by
  have hm' := hm.1
  have hmobs : ∀ x, IsProbabilityMeasure ((M x).map s.observe) :=
    fun x => Measure.isProbabilityMeasure_map (mo s).aemeasurable
  have he : Measurable (fun y : Report d => e y.1) :=
    (measurable_of_countable e).comp measurable_fst
  refine ⟨hmobs, he, fun y => hm.2.1 y.1, hm.2.2.1, ?_⟩
  intro x x' hx
  dsimp only
  unfold fails
  rw [Measure.map_apply (mo s) (by exact measurableSet_lt (Measure.measurable_rnDeriv _ _) he.neg.exp.ennreal_ofReal)]
  refine (measure_mono_ae ?_).trans (hm.2.2.2 x x' hx)
  filter_upwards [stop_rn s (M x) (M x')] with w hw hf
  refine ⟨s.index w, ?_⟩
  unfold fails prefixLaw
  rw [← hw]
  exact hf
