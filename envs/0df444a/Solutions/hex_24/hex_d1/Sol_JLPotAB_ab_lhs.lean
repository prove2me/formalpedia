-- Prove2me | solution 1 for JLPotAB.ab_lhs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:27.968471+00:00
-- url     : https://prove2.me/submissions/5db6a62b-f4ac-46af-a279-c399bb1bad3d

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB

open MeasureTheory Set

namespace ALAux
open JLPot

variable {n : ℕ}

theorem bidCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) : Monotone (bidCDF μ w) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun p (hp : p.2 ≤ a) => show p.2 ≤ b from le_trans hp hab))

theorem compCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (j : Fin (n + 1)) : Monotone (compCDF μ j) := fun a b hab =>
  Finset.prod_le_prod (fun k _ => ENNReal.toReal_nonneg) (fun k _ => bidCDF_mono μ k hab)

theorem compCDF_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (w : Fin (n + 1)) (t : ℝ) :
    0 ≤ compCDF μ w t := Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)

theorem compCDF_le_one (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (w : Fin (n + 1)) (t : ℝ) : compCDF μ w t ≤ 1 :=
  Finset.prod_le_one (fun _ _ => ENNReal.toReal_nonneg) (fun k _ =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))

theorem maxBid_meas : Measurable (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => fun x : Fin (n + 1) → ℝ × ℝ => (x j).2) := by
    funext x; simp [maxBid, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun j _ => (measurable_pi_apply j).snd)

theorem maxVal_meas : Measurable (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => fun x : Fin (n + 1) → ℝ × ℝ => (x j).1) := by
    funext x; simp [maxVal, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun j _ => (measurable_pi_apply j).fst)

theorem pi_update {N : ℕ} {X : Type*} [MeasurableSpace X] (μ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (w : Fin N) (f : (Fin N → X) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ y, f y ∂(Measure.pi μ) = ∫⁻ q, ∫⁻ y, f (Function.update y w q) ∂(Measure.pi μ) ∂(μ w) := by
  have hupd : Measurable (fun p : (Fin N → X) × X => Function.update p.1 w p.2) :=
    measurable_update'
  have hg : Measurable (fun y => ∫⁻ q, f (Function.update y w q) ∂(μ w)) :=
    (hf.comp hupd).lintegral_prod_right'
  have key : ∫⁻ y, f y ∂(Measure.pi μ) =
      ∫⁻ y, (∫⁻ q, f (Function.update y w q) ∂(μ w)) ∂(Measure.pi μ) := by
    refine lintegral_eq_of_lmarginal_eq {w} hf hg ?_
    funext x
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [Function.update_idem]
    rw [lintegral_const, measure_univ, mul_one]
  rw [key, lintegral_lintegral_swap]
  exact (hf.comp hupd).aemeasurable

theorem ties_sum (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ℝ) (ψ : Fin (n + 1) → (Fin (n + 1) → ℝ × ℝ) → ENNReal) (hψ : ∀ w, Measurable (ψ w)) :
    ∑ w, ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        ψ w (Function.update y w p) else 0) ∂(Measure.pi μ) else 0) ∂(μ w) =
    ∫⁻ y, ∑ w, (if g < (y w).2 ∧ maxBid y ≤ (y w).2 then ψ w y else 0) ∂(Measure.pi μ) := by
  classical
  have hF : ∀ w, Measurable (fun y : Fin (n + 1) → ℝ × ℝ =>
      if g < (y w).2 ∧ maxBid y ≤ (y w).2 then ψ w y else 0) := by
    intro w
    refine Measurable.ite ?_ (hψ w) measurable_const
    exact (measurableSet_lt measurable_const (measurable_pi_apply w).snd).inter
      (measurableSet_le maxBid_meas (measurable_pi_apply w).snd)
  rw [lintegral_finsetSum _ (fun w _ => hF w)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [pi_update μ w _ (hF w)]
  refine lintegral_congr (fun p => ?_)
  simp only [Function.update_self]
  by_cases hp : g < p.2
  · simp only [hp, true_and, if_true]
  · simp only [hp, false_and, if_false, lintegral_zero]

/-- The box `{y : all bids of y[j ← q] are ≤ q.2}` has measure `G_j(q.2)`. -/
theorem box (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : Fin (n + 1)) (q : ℝ × ℝ) :
    (Measure.pi μ) {y | maxBid (Function.update y j q) ≤ q.2} =
      ENNReal.ofReal (compCDF μ j q.2) := by
  classical
  have hset : {y : Fin (n + 1) → ℝ × ℝ | maxBid (Function.update y j q) ≤ q.2} =
      Set.pi univ (fun k => if k = j then univ else {p : ℝ × ℝ | p.2 ≤ q.2}) := by
    ext y
    simp only [mem_setOf_eq, maxBid, Finset.sup'_le_iff, Finset.mem_univ, true_implies,
      Set.mem_pi, mem_univ]
    constructor
    · intro hy k
      by_cases hk : k = j
      · simp [hk]
      · have := hy k
        rw [Function.update_of_ne hk] at this
        simp [hk, this]
    · intro hy k
      by_cases hk : k = j
      · subst hk; simp
      · have := hy k
        rw [Function.update_of_ne hk]
        simpa [hk] using this
  rw [hset, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [if_true, measure_univ, one_mul]
  unfold compCDF bidCDF
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  refine Finset.prod_congr rfl (fun k hk => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hk), ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem Bterm (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ℝ) (j : Fin (n + 1)) :
    ∫⁻ p, ENNReal.ofReal (if g < p.2 then p.1 * compCDF μ j p.2 else 0) ∂(μ j) =
    ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y j p) ≤ p.2 then
        ENNReal.ofReal p.1 else 0) ∂(Measure.pi μ) else 0) ∂(μ j) := by
  classical
  refine lintegral_congr (fun p => ?_)
  by_cases hp : g < p.2
  · simp only [hp, if_true]
    have hS : MeasurableSet {y : Fin (n + 1) → ℝ × ℝ | maxBid (Function.update y j p) ≤ p.2} :=
      measurableSet_le (maxBid_meas.comp (measurable_update'.comp
        (measurable_id.prodMk measurable_const))) measurable_const
    have : (fun y : Fin (n + 1) → ℝ × ℝ =>
        if maxBid (Function.update y j p) ≤ p.2 then ENNReal.ofReal p.1 else 0) =
        {y | maxBid (Function.update y j p) ≤ p.2}.indicator (fun _ => ENNReal.ofReal p.1) := by
      funext y; simp [Set.indicator]
    rw [this, lintegral_indicator_const hS, box, ENNReal.ofReal_mul' (compCDF_nonneg μ j _)]
  · simp [hp]

end ALAux

open ALAux JLPot in
theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : JLPot.Reg μ g V) :
    ENNReal.ofReal ((∫ x, (if g < JLPot.maxBid x then JLPot.maxVal x else 0) ∂(Measure.pi μ)) -
      ∑ j, ∫ p, (if g < p.2 then p.1 * JLPot.compCDF μ j p.2 else 0) ∂(μ j)) ≤
    ∑ w, ∫⁻ p, (if g < p.2 then ∫⁻ y, (if JLPot.maxBid (Function.update y w p) ≤ p.2 then
        ENNReal.ofReal (JLPot.maxVal (Function.update y w p) - p.1) else 0) ∂(Measure.pi μ)
        else 0) ∂(μ w) := by
  classical
  have := h.prob
  have hvals : ∀ᵐ y ∂(Measure.pi μ), ∀ j, 0 ≤ (y j).1 ∧ (y j).1 ≤ V :=
    ae_all_iff.2 (fun j => (measurePreserving_eval μ j).quasiMeasurePreserving.ae (h.val j)
      |>.mono (fun y hy => ⟨hy.1, hy.2.1⟩))
  have hM0 : ∀ᵐ y ∂(Measure.pi μ), 0 ≤ maxVal y := hvals.mono fun y hy =>
    le_trans (hy 0).1 (Finset.le_sup' (fun j => (y j).1) (Finset.mem_univ 0))
  have hMV : ∀ᵐ y ∂(Measure.pi μ), maxVal y ≤ V := hvals.mono fun y hy =>
    Finset.sup'_le _ _ (fun j _ => (hy j).2)
  -- the A term
  set fA : (Fin (n + 1) → ℝ × ℝ) → ℝ := fun x => if g < maxBid x then maxVal x else 0 with hfA
  have hfAm : Measurable fA :=
    Measurable.ite (measurableSet_lt measurable_const maxBid_meas) maxVal_meas measurable_const
  have hA : ∫ x, fA x ∂(Measure.pi μ) = (∫⁻ x, ENNReal.ofReal (fA x) ∂(Measure.pi μ)).toReal := by
    refine integral_eq_lintegral_of_nonneg_ae ?_ hfAm.aestronglyMeasurable
    filter_upwards [hM0] with x hx
    simp only [hfA, Pi.zero_apply]
    split_ifs <;> simp [hx]
  have hAfin : ∫⁻ x, ENNReal.ofReal (fA x) ∂(Measure.pi μ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal V ∂(Measure.pi μ)) (by simp)
      (lintegral_mono_ae ?_)
    filter_upwards [hMV] with x hx
    simp only [hfA]
    split_ifs
    · exact ENNReal.ofReal_le_ofReal hx
    · simp
  -- the B terms
  set fB : Fin (n + 1) → ℝ × ℝ → ℝ := fun j p =>
    if g < p.2 then p.1 * compCDF μ j p.2 else 0 with hfB
  have hfBm : ∀ j, Measurable (fB j) := fun j =>
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (measurable_fst.mul ((compCDF_mono μ j).measurable.comp measurable_snd)) measurable_const
  have hB : ∀ j, ∫ p, fB j p ∂(μ j) = (∫⁻ p, ENNReal.ofReal (fB j p) ∂(μ j)).toReal := by
    intro j
    refine integral_eq_lintegral_of_nonneg_ae ?_ (hfBm j).aestronglyMeasurable
    filter_upwards [h.val j] with p hp
    simp only [hfB, Pi.zero_apply]
    split_ifs
    · exact mul_nonneg hp.1 (compCDF_nonneg μ j _)
    · exact le_rfl
  have hBfin : ∀ j, ∫⁻ p, ENNReal.ofReal (fB j p) ∂(μ j) ≠ ⊤ := by
    intro j
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal V ∂(μ j)) (by simp)
      (lintegral_mono_ae ?_)
    filter_upwards [h.val j] with p hp
    simp only [hfB]
    split_ifs
    · apply ENNReal.ofReal_le_ofReal
      calc p.1 * compCDF μ j p.2 ≤ p.1 * 1 :=
            mul_le_mul_of_nonneg_left (compCDF_le_one μ j _) hp.1
        _ ≤ V := by rw [mul_one]; exact hp.2.1
    · simp
  -- rewrite the goal in ENNReal
  have hsumB : ∑ j, ∫ p, fB j p ∂(μ j) = (∑ j, ∫⁻ p, ENNReal.ofReal (fB j p) ∂(μ j)).toReal := by
    rw [ENNReal.toReal_sum (fun j _ => hBfin j)]
    exact Finset.sum_congr rfl (fun j _ => hB j)
  have hBsum_fin : (∑ j, ∫⁻ p, ENNReal.ofReal (fB j p) ∂(μ j)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun j _ => hBfin j)
  show ENNReal.ofReal (∫ x, fA x ∂(Measure.pi μ) - ∑ j, ∫ p, fB j p ∂(μ j)) ≤ _
  rw [hA, hsumB, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAfin,
    ENNReal.ofReal_toReal hBsum_fin]
  -- representations as integrals over profiles
  have hEm : ∀ w, MeasurableSet {y : Fin (n + 1) → ℝ × ℝ | g < (y w).2 ∧ maxBid y ≤ (y w).2} :=
    fun w => by
      rw [Set.setOf_and]
      exact (measurableSet_lt measurable_const (measurable_pi_apply w).snd).inter
        (measurableSet_le maxBid_meas (measurable_pi_apply w).snd)
  have hBrep : (∑ j, ∫⁻ p, ENNReal.ofReal (fB j p) ∂(μ j)) =
      ∫⁻ y, ∑ w, (if g < (y w).2 ∧ maxBid y ≤ (y w).2 then ENNReal.ofReal (y w).1 else 0)
        ∂(Measure.pi μ) := by
    rw [← ties_sum μ g (fun w y => ENNReal.ofReal (y w).1)
      (fun w => ENNReal.measurable_ofReal.comp (measurable_pi_apply w).fst)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Bterm μ g j]
    simp only [Function.update_self]
  have hRrep : (∑ w, ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        ENNReal.ofReal (maxVal (Function.update y w p) - p.1) else 0) ∂(Measure.pi μ)
        else 0) ∂(μ w)) =
      ∫⁻ y, ∑ w, (if g < (y w).2 ∧ maxBid y ≤ (y w).2 then
        ENNReal.ofReal (maxVal y - (y w).1) else 0) ∂(Measure.pi μ) := by
    rw [← ties_sum μ g (fun w y => ENNReal.ofReal (maxVal y - (y w).1))
      (fun w => ENNReal.measurable_ofReal.comp (maxVal_meas.sub (measurable_pi_apply w).fst))]
    simp only [Function.update_self]
  rw [hBrep, hRrep, tsub_le_iff_left, ← lintegral_add_left]
  · refine lintegral_mono (fun y => ?_)
    simp only [hfA]
    by_cases hb : g < maxBid y
    · rw [if_pos hb]
      obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j => (y j).2)
      have hE : g < (y j0).2 ∧ maxBid y ≤ (y j0).2 := by
        have e : maxBid y = (y j0).2 := hj0
        exact ⟨e ▸ hb, e.le⟩
      calc ENNReal.ofReal (maxVal y)
          = ENNReal.ofReal ((y j0).1 + (maxVal y - (y j0).1)) := by ring_nf
        _ ≤ ENNReal.ofReal (y j0).1 + ENNReal.ofReal (maxVal y - (y j0).1) :=
            ENNReal.ofReal_add_le
        _ ≤ _ := by
          refine add_le_add ?_ ?_
          · have := Finset.single_le_sum (f := fun w => if g < (y w).2 ∧ maxBid y ≤ (y w).2 then
              ENNReal.ofReal (y w).1 else 0) (fun _ _ => zero_le) (Finset.mem_univ j0)
            simp only [hE, and_self, if_true] at this
            exact this
          · have := Finset.single_le_sum (f := fun w => if g < (y w).2 ∧ maxBid y ≤ (y w).2 then
              ENNReal.ofReal (maxVal y - (y w).1) else 0) (fun _ _ => zero_le) (Finset.mem_univ j0)
            simp only [hE, and_self, if_true] at this
            exact this
    · rw [if_neg hb, ENNReal.ofReal_zero]
      exact zero_le
  · exact Finset.measurable_sum _ (fun w _ => Measurable.ite (hEm w)
      (ENNReal.measurable_ofReal.comp (measurable_pi_apply w).fst) measurable_const)
