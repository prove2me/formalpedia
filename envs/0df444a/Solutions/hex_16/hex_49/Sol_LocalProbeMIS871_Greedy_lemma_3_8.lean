-- Prove2me | solution 1 for LocalProbeMIS871.Greedy.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T19:31:00.105538+00:00
-- url     : https://prove2.me/submissions/be9e3640-59f3-4d66-9736-2238525d88c8

import Definitions.hex_66.hex_a7.Def_LocalProbeMIS871_Greedy_Elimination

section

open MeasureTheory Filter Set
open scoped BigOperators Classical Interval Topology ENNReal
open LocalProbeMIS871.Greedy
noncomputable section
set_option autoImplicit false

variable {n : ℕ}

private theorem prob_rankLaw (n : ℕ) : IsProbabilityMeasure (rankLaw n) := by
  letI : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by
    simp [Measure.restrict_apply_univ, Real.volume_Ioo]⟩
  unfold rankLaw
  infer_instance

private theorem prob_forcedLaw (v : Fin n) : IsProbabilityMeasure (forcedLaw v) := by
  letI := prob_rankLaw n
  exact Measure.isProbabilityMeasure_map (measurable_update_left.aemeasurable)

private theorem bounds_forcedLaw (v : Fin n) :
    ∀ᵐ r ∂forcedLaw v, ∀ u, 0 < r u ∧ r u ≤ 1 := by
  apply ae_all_iff.2
  intro u
  unfold forcedLaw
  apply (ae_map_iff (measurable_update_left.aemeasurable) ((measurable_pi_apply u) measurableSet_Ioc)).2
  by_cases huv : u = v
  · subst u
    simp [forceRoot]
  · have h : ∀ᵐ r ∂rankLaw n, r u ∈ Ioo (0 : ℝ) 1 :=
      Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [h] with r hr
    simpa [forceRoot, Function.update_of_ne huv] using And.intro hr.1 hr.2.le

private theorem tau_bounds (G : SimpleGraph (Fin n)) (r : Fin n → ℝ)
    (hr : ∀ u, 0 < r u ∧ r u ≤ 1) (u : Fin n) : 0 < tau G r u ∧ tau G r u ≤ r u := by
  classical
  let K := key r
  let S := (insert u (G.neighborFinset u)).filter (fun w => RGMISFast.inMIS G K w = true)
  have hS : S.Nonempty := RGMISFast.tauSet_nonempty G K u
  let m := (S.image K).min' (hS.image K)
  change 0 < (ofLex m).1 ∧ (ofLex m).1 ≤ r u
  constructor
  · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image K))
    change K w = m at hw
    rw [← hw]
    exact (hr w).1
  · apply Prod.Lex.monotone_fst_ofLex (b := K u)
    by_cases hu : RGMISFast.inMIS G K u = true
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp [S, hu]))
    · have hz : RGMISFast.inMIS G K u = false := Bool.eq_false_iff.mpr hu
      rw [RGMISFast.inMIS_eq] at hz
      obtain ⟨w, _, hw⟩ := List.all_eq_false.mp hz
      have hkw := (RGMISFast.mem_lowerNbrs G K).mp w.property
      have hwyes : RGMISFast.inMIS G K w.val = true := by simpa using hw
      exact le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem K (show w.val ∈ S by
        simp [S, hwyes, hkw.1]))) hkw.2.le

private theorem weight_integrable {s : ℝ} (hs : 1 < s) (A a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => s * t ^ (s-1) * (A - s * Real.log t - 1)) volume a b := by
  have h := ((intervalIntegrable_const (a := a) (b := b) (c := A)).sub
    (intervalIntegral.intervalIntegrable_log'.const_mul s)).sub (intervalIntegrable_const (c := (1 : ℝ)))
  apply h.continuousOn_mul
  exact (continuous_const.mul (Real.continuous_rpow_const (by linarith : 0 ≤ s - 1))).continuousOn

/-- The elementary integral underlying (22). Isolating the logarithm avoids a differentiability
requirement at time zero. -/
private theorem power_log_integral {s τ : ℝ} (hs : 1 < s) (ht : 0 < τ) (A : ℝ) :
    (∫ t in (0 : ℝ)..τ, s * t ^ (s-1) * (A - s * Real.log t - 1)) =
      τ ^ s * (A - s * Real.log τ) := by
  let f := fun t : ℝ => t ^ s * (A - s * Real.log t)
  have hder : ∀ x ∈ Ioo 0 τ, HasDerivAt f (s * x ^ (s-1) * (A - s * Real.log x - 1)) x := by
    intro x hx
    have h := (Real.hasDerivAt_rpow_const (p := s) (Or.inl hx.1.ne')).mul
      ((hasDerivAt_const x A).sub ((Real.hasDerivAt_log hx.1.ne').const_mul s))
    apply h.congr_deriv
    dsimp
    rw [Real.rpow_sub_one hx.1.ne']
    field_simp
    ring
  have hzero : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ s) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : s ≠ 0)] using
        ((Real.continuous_rpow_const (by linarith : 0 ≤ s)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    have H := (h1.mul_const A).sub ((tendsto_log_mul_rpow_nhdsGT_zero (by linarith : 0 < s)).mul_const s)
    have heq : f = fun x : ℝ => x ^ s * A - Real.log x * x ^ s * s := by
      funext x
      dsimp [f]
      ring
    rw [heq]
    simpa only [zero_mul, sub_zero] using H
  have hτ : ContinuousAt f τ := by dsimp [f]; fun_prop (disch := positivity)
  simpa only [sub_zero, f] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    hder (weight_integrable hs A _ _) hzero (hτ.tendsto.mono_left nhdsWithin_le_nhds)

/-- Minus the log of the active non-root weight product; use log differences even at time zero. -/
def timeEnergy (G : SimpleGraph (Fin n)) (v : Fin n) (s : ℝ) (r : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ u ∈ (P G v r t).erase v, (s * (Real.log (r u) - Real.log t) - Real.log (s - 1))

/-- Eq. (23) for the actual cached evaluation and its strict residual time cuts. -/
theorem integrate_timeEnergy (G : SimpleGraph (Fin n)) (v : Fin n) {s : ℝ} (hs : 1 < s)
    (r : Fin n → ℝ) (hr : ∀ u, 0 < r u ∧ r u ≤ 1) :
    IntervalIntegrable (fun t : ℝ => s * t ^ (s-1) * timeEnergy G v s r t) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, s * t ^ (s-1) * timeEnergy G v s r t) =
      s * D G v s r - c s * X G v s r := by
  classical
  let A := fun u => s * Real.log (r u) + 1 - Real.log (s - 1)
  let f := fun (u : Fin n) (t : ℝ) => s * t ^ (s-1) * (A u - s * Real.log t - 1)
  let τ := tau G r
  let S := (R G v r).erase v
  have hτ (u : Fin n) : 0 < τ u ∧ τ u ≤ 1 := ⟨(tau_bounds G r hr u).1,
    (tau_bounds G r hr u).2.trans (hr u).2⟩
  have hcut (t : ℝ) : (P G v r t).erase v = S.filter (fun u => t < τ u) := by
    ext u
    simp only [P, H, S, τ, Finset.mem_erase, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hpoint (t : ℝ) : s * t ^ (s-1) * timeEnergy G v s r t =
      ∑ u ∈ S, (Iio (τ u)).indicator (f u) t := by
    simp only [timeEnergy, hcut, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : t < τ i
    · simp only [hi, if_true, Set.indicator_of_mem (show t ∈ Iio (τ i) from hi), A, f]
      ring
    · simp [hi, Set.indicator_of_notMem (show t ∉ Iio (τ i) from hi)]
  simp_rw [hpoint]
  have hi (u : Fin n) : IntervalIntegrable ((Iio (τ u)).indicator (f u)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_indicator_iff measurableSet_Iio]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (weight_integrable hs (A u) 0 1)).mono_set inter_subset_right
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrable_finsetSum S fun i _ => (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hi i)
  rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
  unfold D X
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∫ t in (0 : ℝ)..1, {x | x ≤ τ i}.indicator (f i) t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne (τ i)] with t ht _
      by_cases hlt : t < τ i
      · simp [Set.indicator, mem_Iio, hlt, hlt.le]
      · simp [Set.indicator, mem_Iio, hlt, not_le.mpr (lt_of_le_of_ne (le_of_not_gt hlt) ht.symm)]
    _ = ∫ t in (0 : ℝ)..τ i, f i t := intervalIntegral.integral_indicator ⟨(hτ i).1.le, (hτ i).2⟩
    _ = _ := by
      rw [show (∫ t in (0 : ℝ)..τ i, f i t) = τ i ^ s * (A i - s * Real.log (τ i)) from
        power_log_integral hs (hτ i).1 (A i)]
      change τ i ^ s * (A i - s * Real.log (τ i)) =
        s * (τ i ^ s * Real.log (r i / τ i)) - c s * τ i ^ s
      rw [Real.log_div (hr i).1.ne' (hτ i).1.ne']
      dsimp [A, c]; ring

/-- The time probability measure in the proof of Lemma 3.8. -/
def timeLaw (s : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).withDensity (fun t : ℝ => ENNReal.ofReal (s*t^(s-1)))

private theorem time_density_ae {s : ℝ} (hs : 1 < s) : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
    (ENNReal.ofReal (s*t^(s-1))).toReal = s*t^(s-1) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  exact ENNReal.toReal_ofReal (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1.le _))

private theorem time_probability {s : ℝ} (hs : 1 < s) : IsProbabilityMeasure (timeLaw s) := by
  constructor
  unfold timeLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : IntervalIntegrable (fun t : ℝ => s * t ^ (s-1)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s-1)).const_mul s
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < s-1))]
  · simp [sub_add_cancel, Real.zero_rpow (by linarith : s ≠ 0), ne_of_gt (by linarith : 0 < s)]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact mul_nonneg (by linarith) (Real.rpow_nonneg ht.1.le _)

private theorem weighted_energy (G : SimpleGraph (Fin n)) (v : Fin n) {s : ℝ} (hs : 1 < s)
    (r : Fin n → ℝ) (hr : ∀ u, 0 < r u ∧ r u ≤ 1) :
    Integrable (timeEnergy G v s r) (timeLaw s) ∧
    ∫ t, timeEnergy G v s r t ∂timeLaw s = s * D G v s r - c s * X G v s r := by
  have H := integrate_timeEnergy G v hs r hr
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (s*t^(s-1))) := by fun_prop
  have hf : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), ENNReal.ofReal (s*t^(s-1)) < ⊤ := by simp
  have he : (fun t : ℝ => (ENNReal.ofReal (s*t^(s-1))).toReal • timeEnergy G v s r t) =ᵐ[volume.restrict (Ioc 0 1)]
      fun t : ℝ => s * t ^ (s-1) * timeEnergy G v s r t := by
    filter_upwards [time_density_ae hs] with t ht
    simp [ht]
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' hm hf).2 ((integrable_congr he).2 H.1.1)
  · rw [timeLaw, integral_withDensity_eq_integral_toReal_smul hm hf,
      integral_congr_ae he, ← intervalIntegral.integral_of_le zero_le_one]
    exact H.2

/-- All that Lemma 3.8 needs from the fixed-time combinatorics is a jointly measurable,
nonnegative family dominating minus the log weight and obeying the fixed-time moment bound.
This implication proves the supporting analytic part (22)–(25) without assuming any
independence between different elimination times. -/
theorem from_fixed_time (G : SimpleGraph (Fin n)) (v : Fin n) {s : ℝ} (hs : 1 < s)
    (Λ : (Fin n → ℝ) → ℝ → ℝ) (hm : Measurable (Function.uncurry Λ))
    (hn : ∀ r t, 0 ≤ Λ r t)
    (hdom : ∀ᵐ r ∂forcedLaw v, ∀ᵐ t ∂timeLaw s, -timeEnergy G v s r t ≤ Λ r t)
    (hbound : ∀ᵐ t ∂timeLaw s, (∫⁻ r, ENNReal.ofReal (Real.exp (Λ r t)) ∂forcedLaw v) ≤ 2) :
    ∃ L₁ : (Fin n → ℝ) → ℝ, Measurable L₁ ∧ (∀ r, 0 ≤ L₁ r) ∧
      (∀ᵐ r ∂forcedLaw v, c s * X G v s r ≤ s * D G v s r + L₁ r) ∧
      ExpBound (forcedLaw v) L₁ 2 := by
  letI := prob_forcedLaw v
  letI := time_probability hs
  let μ := forcedLaw v
  let ν := timeLaw s
  let e := fun p : (Fin n → ℝ) × ℝ => Real.exp (Λ p.1 p.2)
  have he : Measurable e := Real.measurable_exp.comp hm
  have hint : (∫⁻ p, ENNReal.ofReal (e p) ∂μ.prod ν) ≤ 2 := calc
    _ = ∫⁻ t, ∫⁻ r, ENNReal.ofReal (e (r,t)) ∂μ ∂ν := lintegral_prod_symm _ he.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ _t, (2 : ℝ≥0∞) ∂ν := lintegral_mono_ae hbound
    _ = _ := by simp [ν]
  have hei : Integrable e (μ.prod ν) := ⟨he.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => (Real.exp_pos _).le)).2
      (hint.trans_lt (by norm_num))⟩
  have hΛi : Integrable (Function.uncurry Λ) (μ.prod ν) := by
    apply hei.mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    change ‖Λ p.1 p.2‖ ≤ Real.exp (Λ p.1 p.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn p.1 p.2)]
    linarith [Real.add_one_le_exp (Λ p.1 p.2)]
  let L := fun r => ∫ t, Λ r t ∂ν
  have hL : Measurable L := hm.stronglyMeasurable.integral_prod_right.measurable
  refine ⟨L, hL, fun r => integral_nonneg (hn r), ?_, hL.aemeasurable, ?_⟩
  · filter_upwards [hdom, bounds_forcedLaw v, hΛi.prod_right_ae] with r hd hr hi
    obtain ⟨hfi, hval⟩ := weighted_energy G v hs r hr
    have hle := integral_mono_ae hfi.neg hi hd
    change (∫ t, -timeEnergy G v s r t ∂timeLaw s) ≤ ∫ t, Λ r t ∂timeLaw s at hle
    rw [integral_neg, hval] at hle
    change c s * X G v s r ≤ s * D G v s r + ∫ t, Λ r t ∂ν
    change -(s * D G v s r - c s * X G v s r) ≤ ∫ t, Λ r t ∂ν at hle
    linarith
  · calc
      (∫⁻ r, ENNReal.ofReal (Real.exp (L r)) ∂μ) ≤ ∫⁻ r, ∫⁻ t, ENNReal.ofReal (e (r,t)) ∂ν ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hΛi.prod_right_ae, hei.prod_right_ae] with r hΛr her
        have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
          (Eventually.of_forall (fun t => Set.mem_univ (Λ r t))) hΛr her
        exact (ENNReal.ofReal_le_ofReal hj).trans_eq (ofReal_integral_eq_lintegral_ofReal her
          (Eventually.of_forall fun _ => (Real.exp_pos _).le))
      _ = _ := (lintegral_prod _ he.ennreal_ofReal.aemeasurable).symm
      _ ≤ _ := by simpa using hint

end
end

section

open RGMISFast
open List
open scoped BigOperators Classical
noncomputable section
set_option autoImplicit false

namespace MISClosure
variable {V α : Type*} [Fintype V] [LinearOrder V] [LinearOrder α]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (r : V → α) (root : V)

private theorem sortedScan (s : Finset V) :
    (scanOrder r s).Pairwise (fun x y => r x ≤ r y) := by
  rcases s with ⟨m, hm⟩
  induction m using Quot.ind with
  | mk l =>
    simp only [scanOrder, Multiset.map_coe, Quot.liftOn_mk, List.pairwise_map]
    apply (List.pairwise_insertionSort _ _).imp_of_mem
    intro x y hx hy hxy
    have hx' := (List.perm_insertionSort (· ≤ ·) _).mem_iff.mp hx
    have hy' := (List.perm_insertionSort (· ≤ ·) _).mem_iff.mp hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy'
    exact Prod.Lex.monotone_fst_ofLex hxy

private def seen (st : RunState V) : Finset V :=
  ((st.trace.filter (fun e => e.fresh)).map (fun e => e.callee)).toFinset

private def anchored (u : V) (S : Finset V) : Prop := u = root ∨
  ∃ w ∈ S, G.Adj w u ∧ r u < r w ∧ r u ≤ RGMISFast.tau G r w

private def sound (st : RunState V) : Prop :=
  (∀ u b, st.memo u = some b → b = inMIS G r u ∧ u ∈ seen st) ∧
  ∀ u ∈ seen st, anchored G r root u (seen st)

private lemma anchored_mono {u : V} {S T : Finset V} (hST : S ⊆ T)
    (h : anchored G r root u S) : anchored G r root u T := by
  rcases h with h | ⟨w, hw, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨w, hST hw, hs⟩

private lemma seen_fresh (st : RunState V) (u : V) (caller : Option V) :
    seen {st with count := st.count+1, trace := st.trace ++ [⟨caller, u, true⟩]} =
      insert u (seen st) := by ext; simp [seen, or_comm]

private lemma seen_old (st : RunState V) (u : V) (caller : Option V) :
    seen {st with trace := st.trace ++ [⟨caller, u, false⟩]} = seen st := by simp [seen]

private lemma fresh_sound (st : RunState V) (u : V) (caller : Option V) (h : sound G r root st)
    (hu : anchored G r root u (seen st)) :
    sound G r root {st with count := st.count+1, trace := st.trace ++ [⟨caller,u,true⟩]} := by
  unfold sound
  rw [seen_fresh]
  constructor
  · intro w b hb
    obtain ⟨he, hs⟩ := h.1 w b hb
    exact ⟨he, Finset.mem_insert_of_mem hs⟩
  · intro w hw
    refine anchored_mono G r root (Finset.subset_insert _ _) ?_
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hu
    · exact h.2 w hw

private lemma memo_sound (st : RunState V) (u : V) (b : Bool) (h : sound G r root st)
    (hu : u ∈ seen st) (hb : b = inMIS G r u) :
    sound G r root {st with memo := Function.update st.memo u (some b)} := by
  refine ⟨?_, h.2⟩
  intro w b' hget
  by_cases hw : w = u
  · subst w
    change Function.update st.memo u (some b) u = some b' at hget
    simp only [Function.update_self, Option.some.injEq] at hget
    exact ⟨hget ▸ hb, hu⟩
  · change Function.update st.memo u (some b) w = some b' at hget
    rw [Function.update_of_ne hw] at hget
    exact h.1 w b' hget

/-- If the scan has reached a neighbor without finding a selected predecessor, the neighbor's
key cannot exceed the settling key of the current vertex. -/
private lemma reached_le {u : V} (w : {z // z ∈ lowerNbrs G r u})
    (pre tail : List {z // z ∈ lowerNbrs G r u})
    (hc : pre ++ w :: tail = (lowerNbrs G r u).attach)
    (hpre : ¬∃ y ∈ pre, inMIS G r y.val = true) : r w ≤ RGMISFast.tau G r u := by
  classical
  apply le_of_not_gt
  intro hbad
  let A := (insert u (G.neighborFinset u)).filter (fun z => inMIS G r z = true)
  obtain ⟨z, hzA, hzkey⟩ := Finset.mem_image.mp (Finset.min'_mem _ ((tauSet_nonempty G r u).image r))
  have hzlt : r z < r w := hzkey ▸ hbad
  obtain ⟨hnear, hsel⟩ := Finset.mem_filter.mp hzA
  have hwu := (mem_lowerNbrs G r).mp w.property
  have hz_ne : z ≠ u := by rintro rfl; exact (not_lt_of_ge hwu.2.le) hzlt
  have hzu : G.Adj u z := by simpa [hz_ne] using hnear
  let y : {z // z ∈ lowerNbrs G r u} := ⟨z, (mem_lowerNbrs G r).mpr ⟨hzu, hzlt.trans hwu.2⟩⟩
  have hy : y ∈ pre ++ w :: tail := hc ▸ List.mem_attach _ _
  rcases List.mem_append.mp hy with hy|hy
  · exact hpre ⟨y, hy, hsel⟩
  · have hs : ((lowerNbrs G r u).attach).Pairwise (fun a b => r a.val ≤ r b.val) := by
      apply (List.pairwise_map (f := Subtype.val) (R := fun a b => r a ≤ r b)).mp
      simpa [lowerNbrs] using sortedScan r ((G.neighborFinset u).filter (fun z => r z < r u))
    rw [← hc] at hs
    rcases List.mem_cons.mp hy with he|ht
    · exact hzlt.ne (congrArg (fun q => r q.val) he)
    · have hsorted := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 y ht
      exact (not_le_of_gt hzlt) hsorted

private theorem call_sound : ∀ k (caller : Option V) (u : V) (hu : rk r u < k)
    (st : RunState V), sound G r root st → anchored G r root u (seen st) →
    let out := callF G r k caller u hu st
    out.1 = inMIS G r u ∧ seen st ⊆ seen out.2 ∧ u ∈ seen out.2 ∧ sound G r root out.2 := by
  intro k
  induction k with
  | zero => intro caller u hu; omega
  | succ k ih =>
    intro caller u hu st hs ha
    dsimp only
    rw [callF]
    cases hb : st.memo u with
    | some b =>
      simp only
      rw [seen_old]
      obtain ⟨hb', hu'⟩ := hs.1 u b hb
      refine ⟨hb', fun _ h => h, hu', ?_⟩
      unfold sound
      simpa only [sound, seen_old] using hs
    | none =>
      let st₁ : RunState V := {st with count := st.count+1, trace := st.trace ++ [⟨caller,u,true⟩]}
      let W := {x // x ∈ lowerNbrs G r u}
      let nodes := (lowerNbrs G r u).attach
      have hl (w : W) : rk r w.val < k := by
        have := rk_lt r ((mem_lowerNbrs G r).mp w.property).2
        omega
      let step := fun (z : Bool × RunState V) (w : W) => if z.1 then z
          else callF G r k (some u) w.val (hl w) z.2
      let out := nodes.foldl step (false, st₁)
      have loop (todo : List W) : ∀ (pre : List W) (z : Bool × RunState V), pre ++ todo = nodes →
          sound G r root z.2 → u ∈ seen z.2 →
          (z.1 = true ↔ ∃ w ∈ pre, inMIS G r w.val = true) →
          let y := todo.foldl step z
          (y.1 = true ↔ ∃ w ∈ nodes, inMIS G r w.val = true) ∧
            seen z.2 ⊆ seen y.2 ∧ u ∈ seen y.2 ∧ sound G r root y.2 := by
        induction todo with
        | nil =>
          intro pre z he hz hzu hflag
          simp only [List.append_nil] at he
          exact ⟨he ▸ hflag, fun _ h => h, hzu, hz⟩
        | cons w tail rec =>
          intro pre z he hz hzu hflag
          let z' := step z w
          have H : sound G r root z'.2 ∧ seen z.2 ⊆ seen z'.2 ∧
              (z'.1 = true ↔ ∃ a ∈ pre ++ [w], inMIS G r a.val = true) := by
            cases hf : z.1 with
            | true =>
              have heq : z' = z := by simp [z', step, hf]
              rw [heq]
              obtain ⟨a, hmem, hsel⟩ := hflag.mp hf
              exact ⟨hz, fun _ h => h, ⟨fun _ => ⟨a, List.mem_append_left _ hmem, hsel⟩, fun _ => hf⟩⟩
            | false =>
              have hp : ¬∃ a ∈ pre, inMIS G r a.val = true := fun h => by simpa [hf] using hflag.mpr h
              have hw := (mem_lowerNbrs G r).mp w.property
              have hanch : anchored G r root w.val (seen z.2) :=
                Or.inr ⟨u, hzu, hw.1, hw.2, reached_le G r w pre tail he hp⟩
              obtain ⟨hb', hmono, _, hsound⟩ := ih (some u) w.val (hl w) z.2 hz hanch
              have heq : z' = callF G r k (some u) w.val (hl w) z.2 := by simp [z', step, hf]
              rw [heq]
              refine ⟨hsound, hmono, ?_⟩
              rw [hb']
              constructor
              · exact fun h => ⟨w, by simp, h⟩
              · rintro ⟨a, hm, ha'⟩
                rcases List.mem_append.mp hm with hm|hm
                · exact (hp ⟨a, hm, ha'⟩).elim
                · simpa only [List.mem_singleton.mp hm] using ha'
          obtain ⟨hs', hmono, hflag'⟩ := H
          obtain ⟨h1, h2, h3, h4⟩ := rec (pre ++ [w]) z' (by simpa using he) hs' (hmono hzu) hflag'
          exact ⟨h1, hmono.trans h2, h3, h4⟩
      have hseen₁ : seen st₁ = insert u (seen st) := seen_fresh st u caller
      have hs₁ : sound G r root st₁ := fresh_sound G r root st u caller hs ha
      have hu₁ : u ∈ seen st₁ := by rw [hseen₁]; exact Finset.mem_insert_self ..
      obtain ⟨hflag, hmono, hmem, hsound⟩ := loop nodes [] (false,st₁) rfl hs₁ hu₁ (by simp)
      have hres : (!out.1) = inMIS G r u := by
        rw [inMIS_eq]
        cases ho : out.1 with
        | false =>
          symm
          apply List.all_eq_true.mpr
          intro w hw
          by_cases h : inMIS G r w.val = true
          · have hcontr : out.1 = true := hflag.mpr ⟨w,hw,h⟩
            simp [ho] at hcontr
          · simpa using h
        | true =>
          symm
          apply List.all_eq_false.mpr
          obtain ⟨w, hw, hyes⟩ := hflag.mp ho
          exact ⟨w, hw, by simp [hyes]⟩
      exact ⟨hres, Finset.Subset.trans (show seen st ⊆ seen st₁ by rw [hseen₁]; exact Finset.subset_insert ..) hmono,
        hmem, memo_sound G r root out.2 u (!out.1) hsound hmem hres⟩

/-- Every evaluated non-root vertex has an evaluated caller of higher key whose settling key
is at least the callee's key. This uses the actual early stopping and memo table. -/
theorem fresh_anchored (u : V)
    (hu : u ∈ (((run G r root).2.trace.filter (fun e => e.fresh)).map (fun e => e.callee)).toFinset)
    (hne : u ≠ root) : ∃ w ∈ (((run G r root).2.trace.filter (fun e => e.fresh)).map (fun e => e.callee)).toFinset,
      G.Adj w u ∧ r u < r w ∧ r u ≤ RGMISFast.tau G r w := by
  have h0 : sound G r root initState := by simp [sound, seen, initState]
  have ha : anchored G r root root (seen initState) := Or.inl rfl
  have H := (call_sound G r root _ none root (Nat.lt_succ_self _) _ h0 ha).2.2.2.2 u hu
  exact H.resolve_left hne

end MISClosure

end
end

section

open MeasureTheory Filter Set
open scoped BigOperators Classical Topology ENNReal
open LocalProbeMIS871.Greedy
noncomputable section
set_option autoImplicit false
namespace MISPacking
variable {n : ℕ}

/-- Recolor a surviving high coordinate as a low one. Its absolute derivative is exactly
its weight in the residual-set generating function. -/
def foldRank (s t x : ℝ) := t^s * (x^(1-s) - 1)
def slope (s t x : ℝ) := t^s * (1-s) * x^(-s)

theorem fold_anti {s t : ℝ} (hs : 1 < s) (ht : 0 < t) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    foldRank s t b < foldRank s t a := by
  unfold foldRank
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.rpow_lt_rpow_of_neg ha hab (by linarith)) _) (Real.rpow_pos_of_pos ht _)

theorem fold_mem {s t x : ℝ} (hs : 1 < s) (ht : 0 < t) (hx : x ∈ Ioo t 1) :
    foldRank s t x ∈ Ioo 0 t := by
  have h₁ := fold_anti hs ht (ht.trans hx.1) hx.2
  have h₂ := fold_anti hs ht ht hx.1
  have he : t^s * t^(1-s) = t := by rw [← Real.rpow_add ht, add_sub_cancel, Real.rpow_one]
  constructor
  · simpa [foldRank] using h₁
  · dsimp [foldRank] at h₂ ⊢
    nlinarith [Real.rpow_pos_of_pos ht s]

private theorem hasDerivFold {x : ℝ} (s t : ℝ) (hx : 0 < x) :
    HasDerivAt (foldRank s t) (slope s t x) x := by
  have H := ((Real.hasDerivAt_rpow_const (p := 1-s) (Or.inl hx.ne')).sub_const 1).const_mul (t^s)
  apply H.congr_deriv
  simp [slope, sub_sub, sub_add_eq_add_sub, mul_assoc]

def encode (s t : ℝ) (C : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ C then foldRank s t (x i) else x i

private def cube (n : ℕ) := (univ : Set (Fin n)).pi (fun _ => Ioo (0:ℝ) 1)
private def cell (C : Finset (Fin n)) (t : ℝ) :=
  cube n ∩ {x | ∀ i ∈ C, t < x i}

private theorem rankLaw_cube : rankLaw n = volume.restrict (cube n) := by
  rw [rankLaw, cube, volume_pi, Measure.restrict_pi_pi]

private theorem mcell (C : Finset (Fin n)) (t : ℝ) : MeasurableSet (cell C t) := by
  refine (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).inter ?_
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_pi_apply i)

private theorem maps_cell (C : Finset (Fin n)) {s t : ℝ} (hs : 1 < s) (ht : t ∈ Ioo 0 1) :
    MapsTo (encode s t C) (cell C t) (cube n) := by
  intro x hx i _
  by_cases hi : i ∈ C
  · have hf := fold_mem hs ht.1 ⟨hx.2 i hi, (hx.1 i trivial).2⟩
    exact by simpa [encode,hi] using And.intro hf.1 (hf.2.trans ht.2)
  · simpa [encode,hi] using hx.1 i trivial

private theorem inject_cell (C : Finset (Fin n)) {s t : ℝ} (hs : 1 < s) (ht : 0 < t) :
    InjOn (encode s t C) (cell C t) := by
  intro x hx y hy he
  funext i
  have h := congrFun he i
  by_cases hi : i ∈ C
  · simp only [encode, hi, if_true] at h
    exact le_antisymm (le_of_not_gt fun hg => (fold_anti hs ht (hy.1 i trivial).1 hg).ne h)
      (le_of_not_gt fun hg => (fold_anti hs ht (hx.1 i trivial).1 hg).ne h.symm)
  · simpa [encode, hi] using h

private def diag (d : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => d i • ContinuousLinearMap.proj i
private lemma det_diag (d : Fin n → ℝ) : (diag d).det = ∏ i, d i := by
  change LinearMap.det (LinearMap.pi fun i => d i • (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) = _
  rw [← Matrix.diagonal_toLin', LinearMap.det_toLin', Matrix.det_diagonal]

private def jac (C : Finset (Fin n)) (s t : ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  if i ∈ C then slope s t (x i) else 1
private theorem deriv_encode (C : Finset (Fin n)) (s t : ℝ) {x : Fin n → ℝ} (hx : x ∈ cell C t) :
    HasFDerivAt (encode s t C) (diag (jac C s t x)) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i ∈ C
  · simpa only [encode, jac, hi, if_true, Function.comp_def] using
      (hasDerivFold s t (hx.1 i trivial).1).comp_hasFDerivAt x (hasFDerivAt_apply i x)
  · simpa only [encode, jac, hi, if_false, one_smul] using (hasFDerivAt_apply (𝕜 := ℝ) i x)

/-- A volume-packing inequality valid for any (even nonmeasurable) decoding score. -/
theorem pack_cell (C : Finset (Fin n)) {s t : ℝ} (hs : 1 < s) (ht : t ∈ Ioo 0 1)
    (g : (Fin n → ℝ) → ℝ≥0∞) :
    (∫⁻ x in cell C t, ENNReal.ofReal (∏ i ∈ C, |slope s t (x i)|) * g (encode s t C x)) ≤
      ∫⁻ x, g x ∂rankLaw n := by
  have he (x : Fin n → ℝ) : |(diag (jac C s t x)).det| = ∏ i ∈ C, |slope s t (x i)| := by
    rw [det_diag, Finset.abs_prod]
    simp only [jac, apply_ite abs, abs_one, Finset.prod_ite_mem, Finset.univ_inter]
  have J := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (mcell C t)
    (fun _ hx => (deriv_encode C s t hx).hasFDerivWithinAt) (inject_cell C hs ht.1) g
  simp_rw [he] at J
  rw [← J, rankLaw_cube]
  exact lintegral_mono_set (maps_cell C hs ht).image_subset

/-- A candidate coloring is reconstructed from the transformed low coordinates. C marks
survivors and A marks accepted vertices from the original low ranks. -/
def rules (G : SimpleGraph (Fin n)) (v : Fin n) (low : Fin n → Prop) (earlier : Fin n → Fin n → Prop)
    (C A : Finset (Fin n)) : Prop := ∀ u,
  let ready := u ≠ v ∧ low u ∧ ¬ ∃ j ∈ A, G.Adj j u ∧ earlier j u
  let touch := G.Adj v u ∨ ∃ j ∈ C, G.Adj j u ∧ earlier j u
  (u ∈ C ↔ ready ∧ touch) ∧ (u ∈ A ↔ ready ∧ ¬ touch)

def decoded (G : SimpleGraph (Fin n)) (v : Fin n) (t : ℝ) (x : Fin n → ℝ) (C : Finset (Fin n)) : Prop :=
  ∃ A, rules G v (fun u => x u ≤ t) (fun j u => x j < x u) C A

private lemma decode_unique (G : SimpleGraph (Fin n)) (v : Fin n) (t : ℝ) (x : Fin n → ℝ)
    (C F : Finset (Fin n)) (hC : decoded G v t x C) (hF : decoded G v t x F) : C = F := by
  obtain ⟨A, hA⟩ := hC
  obtain ⟨B, hB⟩ := hF
  have all (u : Fin n) : (u ∈ C ↔ u ∈ F) ∧ (u ∈ A ↔ u ∈ B) := by
    induction u using (measure (RGMISFast.rk x)).wf.induction with
    | h u ih =>
      have prev (j : Fin n) (hj : x j < x u) := ih j (RGMISFast.rk_lt x hj)
      have P : (∃ j ∈ A, G.Adj j u ∧ x j < x u) ↔ ∃ j ∈ B, G.Adj j u ∧ x j < x u := by
        constructor <;> rintro ⟨j,hj,ha,hlt⟩
        · exact ⟨j,(prev j hlt).2.mp hj,ha,hlt⟩
        · exact ⟨j,(prev j hlt).2.mpr hj,ha,hlt⟩
      have Q : (∃ j ∈ C, G.Adj j u ∧ x j < x u) ↔ ∃ j ∈ F, G.Adj j u ∧ x j < x u := by
        constructor <;> rintro ⟨j,hj,ha,hlt⟩
        · exact ⟨j,(prev j hlt).1.mp hj,ha,hlt⟩
        · exact ⟨j,(prev j hlt).1.mpr hj,ha,hlt⟩
      have h₁ := hA u
      have h₂ := hB u
      simp only [P,Q] at h₁
      exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
  ext u
  exact (all u).1

private theorem measurable_decoded {Ω : Type*} [MeasurableSpace Ω] (G : SimpleGraph (Fin n))
    (v : Fin n) (C : Finset (Fin n)) {t : Ω → ℝ} {x : Ω → Fin n → ℝ} (ht : Measurable t)
    (hx : ∀ i, Measurable (fun p => x p i)) : MeasurableSet {p | decoded G v (t p) (x p) C} := by
  classical
  let code := fun p => ((fun i => decide (x p i ≤ t p)), (fun j u => decide (x p j < x p u)))
  have hm : Measurable code := by
    apply Measurable.prodMk
    · apply measurable_pi_lambda _
      intro i; apply measurable_to_bool
      simpa only [Set.preimage, mem_singleton_iff, decide_eq_true_eq] using measurableSet_le (hx i) ht
    · apply measurable_pi_lambda _
      intro j; apply measurable_pi_lambda _
      intro i; apply measurable_to_bool
      simpa only [Set.preimage, mem_singleton_iff, decide_eq_true_eq] using measurableSet_lt (hx j) (hx i)
  let T : Set ((Fin n → Bool) × (Fin n → Fin n → Bool)) :=
    {b | ∃ A, rules G v (fun i => b.1 i = true) (fun j i => b.2 j i = true) C A}
  have h := hm (T.toFinite.measurableSet)
  simpa [T, code, Set.preimage, decoded] using h

def score (G : SimpleGraph (Fin n)) (v : Fin n) (C : Finset (Fin n))
    (s t : ℝ) (r : Fin n → ℝ) : ℝ :=
  if v ∈ C then 0 else
  if (∀ i ∈ C, t < r i) ∧ decoded G v t (forceRoot v (encode s t C r)) C then
    ∏ i ∈ C, |slope s t (r i)| else 0

def Z (G : SimpleGraph (Fin n)) (v : Fin n) (s t : ℝ) (r : Fin n → ℝ) :=
  ∑ C : Finset (Fin n), score G v C s t r

theorem score_nn (G : SimpleGraph (Fin n)) (v : Fin n) (C : Finset (Fin n))
    (s t : ℝ) (r : Fin n → ℝ) : 0 ≤ score G v C s t r := by
  unfold score; split_ifs <;> positivity

theorem Z_nn (G : SimpleGraph (Fin n)) (v : Fin n) (s t : ℝ) (r : Fin n → ℝ) :
    0 ≤ Z G v s t r := Finset.sum_nonneg fun C _ => score_nn G v C s t r

private theorem measurable_encode {Ω : Type*} [MeasurableSpace Ω] (s : ℝ) (C : Finset (Fin n))
    {t : Ω → ℝ} {r : Ω → Fin n → ℝ} (ht : Measurable t) (hr : ∀ i, Measurable (fun p => r p i)) :
    Measurable (fun p => encode s (t p) C (r p)) := by
  apply measurable_pi_lambda _; intro i
  by_cases hi : i ∈ C <;> simp only [encode, hi, if_false, if_true, foldRank]
  · fun_prop
  · exact hr i

private theorem measurable_score {Ω : Type*} [MeasurableSpace Ω] (G : SimpleGraph (Fin n))
    (v : Fin n) (C : Finset (Fin n)) (s : ℝ) {t : Ω → ℝ} {r : Ω → Fin n → ℝ}
    (ht : Measurable t) (hr : ∀ i, Measurable (fun p => r p i)) :
    Measurable (fun p => score G v C s (t p) (r p)) := by
  classical
  by_cases hv : v ∈ C
  · simp [score,hv]
  simp only [score,hv,if_false]
  have h1 : MeasurableSet {p | ∀ i ∈ C, t p < r p i} := by
    simp only [setOf_forall]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt ht (hr i)
  have he := (measurable_update_left (a := v) (x := (1:ℝ))).comp (measurable_encode s C ht hr)
  apply Measurable.ite (h1.inter (measurable_decoded G v C ht (fun i => (measurable_pi_apply i).comp he)))
  · dsimp [slope]; fun_prop
  · exact measurable_const

theorem measurable_Z {Ω : Type*} [MeasurableSpace Ω] (G : SimpleGraph (Fin n))
    (v : Fin n) (s : ℝ) {t : Ω → ℝ} {r : Ω → Fin n → ℝ}
    (ht : Measurable t) (hr : ∀ i, Measurable (fun p => r p i)) :
    Measurable (fun p => Z G v s (t p) (r p)) :=
  Finset.measurable_sum _ fun C _ => measurable_score G v C s ht hr

private theorem encode_force (C : Finset (Fin n)) (s t : ℝ) (v : Fin n) (x : Fin n → ℝ) :
    forceRoot v (encode s t C (forceRoot v x)) = forceRoot v (encode s t C x) := by
  funext i
  by_cases h : i = v
  · subst i; simp [forceRoot]
  · simp [forceRoot, encode, h]

private def mark (G : SimpleGraph (Fin n)) (v : Fin n) (t : ℝ) (C : Finset (Fin n))
    (x : Fin n → ℝ) : ℝ≥0∞ := if decoded G v t (forceRoot v x) C then 1 else 0

private theorem measurable_mark (G : SimpleGraph (Fin n)) (v : Fin n) (t : ℝ) (C : Finset (Fin n)) :
    Measurable (mark G v t C) := by
  apply Measurable.ite (measurable_decoded G v C measurable_const (fun i =>
    (measurable_pi_apply i).comp (measurable_update_left (a := v) (x := (1:ℝ))))) <;> exact measurable_const

private theorem score_mean_le (G : SimpleGraph (Fin n)) (v : Fin n) (C : Finset (Fin n))
    {s t : ℝ} (hs : 1 < s) (ht : t ∈ Ioo 0 1) :
    (∫⁻ r, ENNReal.ofReal (score G v C s t r) ∂forcedLaw v) ≤ ∫⁻ x, mark G v t C x ∂rankLaw n := by
  classical
  by_cases hv : v ∈ C
  · simp [score,hv]
  have hm := (measurable_score G v C s (t := fun _ : Fin n → ℝ => t) (r := id)
    measurable_const (fun i => measurable_pi_apply i)).ennreal_ofReal
  change Measurable (fun x => ENNReal.ofReal (score G v C s t x)) at hm
  have hroot : Measurable (forceRoot v) := measurable_update_left
  rw [forcedLaw, lintegral_map hm hroot, rankLaw_cube (n := n)]
  let cut := {x : Fin n → ℝ | ∀ i ∈ C, t < x i}
  have hcut : MeasurableSet cut := by
    dsimp [cut]; simp only [setOf_forall]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (measurable_pi_apply i)
  let f := fun x : Fin n → ℝ => ENNReal.ofReal (∏ i ∈ C, |slope s t (x i)|) * mark G v t C (encode s t C x)
  have heq (x : Fin n → ℝ) : ENNReal.ofReal (score G v C s t (forceRoot v x)) = cut.indicator f x := by
    have H (i : Fin n) (hi : i ∈ C) : forceRoot v x i = x i := by
      have : i ≠ v := fun h => hv (h ▸ hi)
      simp [forceRoot, this]
    have HC : (∀ i ∈ C, t < forceRoot v x i) ↔ x ∈ cut := by
      constructor <;> intro h i hi
      · exact (H i hi) ▸ h i hi
      · rw [H i hi]; exact h i hi
    have HP : (∏ i ∈ C, |slope s t (forceRoot v x i)|) = ∏ i ∈ C, |slope s t (x i)| :=
      Finset.prod_congr rfl fun i hi => by rw [H i hi]
    by_cases hc : x ∈ cut <;> by_cases hd : decoded G v t (forceRoot v (encode s t C x)) C <;>
      simp [score, hv, HC, hc, encode_force, HP, f, mark, hd, Set.indicator]
  simp_rw [heq]
  rw [lintegral_indicator hcut, Measure.restrict_restrict hcut, inter_comm]
  simpa only [rankLaw_cube, cell, f, cut] using pack_cell C hs ht (mark G v t C)

/-- At a fixed time the expected sum of weights of all decodable cells is at most one:
change variables separately on each cell; a transformed rank vector decodes at most once. -/
theorem weighted_packing (G : SimpleGraph (Fin n)) (v : Fin n) {s t : ℝ}
    (hs : 1 < s) (ht : t ∈ Ioo 0 1) :
    (∫⁻ r, ENNReal.ofReal (Z G v s t r) ∂forcedLaw v) ≤ 1 := by
  classical
  simp only [Z, ENNReal.ofReal_sum_of_nonneg (fun C _ => score_nn G v C s t _)]
  have hmeas (C : Finset (Fin n)) : Measurable (fun r => ENNReal.ofReal (score G v C s t r)) :=
    (measurable_score G v C s (r := id) measurable_const (fun i => measurable_pi_apply i)).ennreal_ofReal
  rw [lintegral_finsetSum _ (fun C _ => hmeas C)]
  calc
    _ ≤ ∑ C : Finset (Fin n), ∫⁻ x, mark G v t C x ∂rankLaw n := Finset.sum_le_sum fun C _ => score_mean_le G v C hs ht
    _ = ∫⁻ x, ∑ C : Finset (Fin n), mark G v t C x ∂rankLaw n :=
      (lintegral_finsetSum _ (fun C _ => measurable_mark G v t C)).symm
    _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂rankLaw n := by
      apply lintegral_mono; intro x
      change (∑ C, mark G v t C x) ≤ 1
      by_cases h : ∃ C, decoded G v t (forceRoot v x) C
      · obtain ⟨C,hC⟩ := h
        rw [Finset.sum_eq_single C]
        · simp [mark,hC]
        · intro D _ hne
          apply if_neg
          exact fun hD => hne (decode_unique G v t (forceRoot v x) D C hD hC)
        · simp
      · simp only [not_exists] at h
        simp [mark,h]
    _ = _ := by
      simp [rankLaw, Measure.pi_univ, Real.volume_Ioo]

end MISPacking

end
end

section
open MeasureTheory Filter Set
open scoped BigOperators Classical Topology ENNReal
open LocalProbeMIS871.Greedy MISPacking
noncomputable section
set_option autoImplicit false

variable {n : ℕ}

private theorem raw_distinct (i j : Fin n) (hij : i ≠ j) :
    ∀ᵐ x ∂rankLaw n, x i ≠ x j := by
  rw [MISPacking.rankLaw_cube]
  apply ae_restrict_of_ae
  let f := (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  have htop : LinearMap.ker f ≠ ⊤ := by
    intro h
    have hmem : (Pi.single i (1 : ℝ)) ∈ LinearMap.ker f := h ▸ Submodule.mem_top
    simpa [LinearMap.mem_ker, f, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] using hmem
  have H := compl_mem_ae_iff.mpr (Measure.addHaar_submodule volume _ htop)
  filter_upwards [H] with x hx
  simpa [LinearMap.mem_ker, f, sub_eq_zero] using hx

private theorem aego (v : Fin n) : ∀ᵐ r ∂forcedLaw v, GoodRanks v r := by
  have hm : Measurable (forceRoot v) := measurable_update_left
  have hf : ∀ᵐ r ∂forcedLaw v, r v = 1 := by
    apply (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (measurable_pi_apply v) measurable_const)).2
    simp [forceRoot]
  have hn : ∀ᵐ r ∂forcedLaw v, ∀ i, i ≠ v → r i ∈ Ioo (0:ℝ) 1 := by
    apply ae_all_iff.2; intro i; by_cases hi : i = v
    · simp [hi]
    · suffices H : ∀ᵐ r ∂forcedLaw v, r i ∈ Ioo (0:ℝ) 1 by simpa [hi] using H
      apply (ae_map_iff hm.aemeasurable ((measurable_pi_apply i) measurableSet_Ioo)).2
      exact (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_restrict_mem measurableSet_Ioo) |>.mono
        fun x h => by simpa [forceRoot,hi] using h
  have hd : ∀ᵐ r ∂forcedLaw v, ∀ i j, i ≠ j → r i ≠ r j := by
    apply ae_all_iff.2; intro i; apply ae_all_iff.2; intro j
    by_cases hij : i = j
    · simp [hij]
    · suffices H : ∀ᵐ r ∂forcedLaw v, r i ≠ r j by simpa [hij] using H
      by_cases hi : i = v
      · subst i
        filter_upwards [hf,hn] with r h1 h2
        rw [h1]; exact (h2 j (Ne.symm hij)).2.ne.symm
      by_cases hj : j = v
      · subst j
        filter_upwards [hf,hn] with r h1 h2
        rw [h1]; exact (h2 i hij).2.ne
      apply (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl).2
      filter_upwards [raw_distinct i j hij] with x hx
      simpa [forceRoot,hi,hj] using hx
  filter_upwards [hf,hn,hd] with r h1 h2 h3
  exact ⟨h1,h2, fun {i j} h => by_contra fun hne => h3 i j hne h⟩

private theorem good_bounds (v : Fin n) {r : Fin n → ℝ} (hg : GoodRanks v r) (i : Fin n) :
    0 < r i ∧ r i ≤ 1 := by
  by_cases hi : i = v
  · simp [hi,hg.1]
  · exact ⟨(hg.2.1 i hi).1,(hg.2.1 i hi).2.le⟩

private theorem real_lt_key {r : Fin n → ℝ} (hinj : Function.Injective r) {i j : Fin n}
    (hk : key r i < key r j) : r i < r j := by
  rcases Prod.Lex.toLex_lt_toLex.mp hk with h|⟨hr,hl⟩
  · exact h
  · exact ((ne_of_lt hl) (hinj hr)).elim

private theorem chosen_neighbor {G : SimpleGraph (Fin n)} {r : Fin n → ℝ} {i j : Fin n}
    (hsel : RGMISFast.inMIS G (key r) j = true) (hij : G.Adj i j) : tau G r i ≤ r j := by
  apply Prod.Lex.monotone_fst_ofLex (b := key r j)
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (by simp [hsel,hij]))

private theorem earlier_chosen {G : SimpleGraph (Fin n)} {r : Fin n → ℝ} (hr : Function.Injective r)
    {i : Fin n} (hno : RGMISFast.inMIS G (key r) i ≠ true) :
    ∃ j, RGMISFast.inMIS G (key r) j = true ∧ G.Adj i j ∧ r j < r i := by
  have h := Bool.eq_false_iff.mpr hno
  rw [RGMISFast.inMIS_eq] at h
  obtain ⟨j, _, hj⟩ := List.all_eq_false.mp h
  obtain ⟨ha, hr'⟩ := (RGMISFast.mem_lowerNbrs G _).mp j.property
  exact ⟨j, by simpa using hj, ha, real_lt_key hr hr'⟩

private theorem no_earlier_chosen {G : SimpleGraph (Fin n)} {r : Fin n → ℝ} {i j : Fin n}
    (hi : RGMISFast.inMIS G (key r) i = true) (hj : RGMISFast.inMIS G (key r) j = true)
    (hadj : G.Adj i j) (hlt : r j < r i) : False := by
  rw [RGMISFast.inMIS_eq] at hi
  let w : {j // j ∈ RGMISFast.lowerNbrs G (key r) i} :=
    ⟨j,(RGMISFast.mem_lowerNbrs G _).mpr ⟨hadj,Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)⟩⟩
  have h := List.all_eq_true.mp hi w (List.mem_attach ..)
  change (!RGMISFast.inMIS G (key r) j) = true at h
  simp [hj] at h

private theorem active_parent (G : SimpleGraph (Fin n)) (v : Fin n) {r : Fin n → ℝ}
    (hg : GoodRanks v r) (t : ℝ) {u : Fin n} (hu : u ∈ P G v r t) (hne : u ≠ v) :
    ∃ w ∈ P G v r t, G.Adj w u ∧ r u < r w := by
  obtain ⟨huR,huH⟩ := Finset.mem_inter.mp hu
  obtain ⟨w,hw,hwu,hl,htau⟩ := MISClosure.fresh_anchored G (key r) v u huR hne
  have H : t < tau G r u := (Finset.mem_filter.mp huH).2
  have hcut : t < tau G r w := calc
    t < tau G r u := H
    _ ≤ r u := (tau_bounds G r (good_bounds v hg) u).2
    _ ≤ tau G r w := Prod.Lex.monotone_fst_ofLex htau
  exact ⟨w,Finset.mem_inter.mpr ⟨hw,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcut⟩⟩, hwu,real_lt_key hg.2.2 hl⟩

private theorem actual_decodes (G : SimpleGraph (Fin n)) (v : Fin n) {r : Fin n → ℝ}
    (hg : GoodRanks v r) {s t : ℝ} (hs : 1 < s) (ht : t ∈ Ioo 0 1) (hP : (P G v r t).Nonempty) :
    let C := (P G v r t).erase v
    decoded G v t (forceRoot v (encode s t C r)) C := by
  classical
  let B := P G v r t
  let C := B.erase v
  let A := Finset.univ.filter (fun i => r i ≤ t ∧ RGMISFast.inMIS G (key r) i = true)
  let x := encode s t C r
  have hc (i : Fin n) : i ∈ C ↔ i ≠ v ∧ i ∈ B := Finset.mem_erase
  have ha (i : Fin n) : i ∈ A ↔ r i ≤ t ∧ RGMISFast.inMIS G (key r) i = true := by simp [A]
  have htau {i : Fin n} (hi : i ∈ B) : t < tau G r i := (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  have hh {i : Fin n} (hi : i ∈ B) : t < r i := (htau hi).trans_le (tau_bounds G r (good_bounds v hg) i).2
  have hhi {i : Fin n} (hi : i ∈ C) : r i ∈ Ioo t 1 := ⟨hh ((hc i).mp hi).2,(hg.2.1 i ((hc i).mp hi).1).2⟩
  have hnon {i : Fin n} (hi : i ∈ A) : i ∉ C := fun h => (not_le_of_gt (hhi h).1) ((ha i).mp hi).1
  have hxhi {i : Fin n} (hi : i ∈ C) : x i = foldRank s t (r i) := by simp [x,encode,hi]
  have hxlo {i : Fin n} (hi : i ∉ C) : x i = r i := by simp [x,encode,hi]
  have hv : v ∈ B := by
    obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image B r hP
    by_contra hn
    obtain ⟨w,hw,_,hlt⟩ := active_parent G v hg t hz (fun he => hn (he ▸ hz))
    exact hlt.not_ge (hmax w hw)
  have hforce : forceRoot v x = x := by
    funext i; by_cases hi : i = v
    · subst i; simp [forceRoot,x,encode,C,hg.1]
    · simp [forceRoot,hi]
  change decoded G v t (forceRoot v x) C
  rw [hforce]
  have noEdge {i j : Fin n} (hi : i ∈ A) (hj : j ∈ B) : ¬G.Adj i j := by
    intro hed
    have h := chosen_neighbor ((ha i).mp hi).2 hed.symm
    exact (htau hj).not_ge (h.trans ((ha i).mp hi).1)
  let ready := fun u => u ≠ v ∧ x u ≤ t ∧ ¬∃ j ∈ A, G.Adj j u ∧ x j < x u
  let touch := fun u => G.Adj v u ∨ ∃ j ∈ C, G.Adj j u ∧ x j < x u
  have hcRule (u : Fin n) (hu : u ∈ C) : ready u ∧ touch u := by
    obtain ⟨hne,hub⟩ := (hc u).mp hu
    refine ⟨⟨hne, ?_, ?_⟩,?_⟩
    · rw [hxhi hu]; exact (fold_mem hs ht.1 (hhi hu)).2.le
    · rintro ⟨j,hj,hed,_⟩; exact noEdge hj hub hed
    · obtain ⟨w,hw,hadj,hrw⟩ := active_parent G v hg t hub hne
      by_cases hwv : w = v
      · exact Or.inl (hwv ▸ hadj)
      · have hwc := (hc w).mpr ⟨hwv,hw⟩
        refine Or.inr ⟨w,hwc,hadj,?_⟩
        rw [hxhi hu,hxhi hwc]; exact fold_anti hs ht.1 (good_bounds v hg u).1 hrw
  have haRule (u : Fin n) (hu : u ∈ A) : ready u ∧ ¬touch u := by
    obtain ⟨hle,hyes⟩ := (ha u).mp hu
    refine ⟨⟨?_, (hxlo (hnon hu)) ▸ hle, ?_⟩, ?_⟩
    · rintro rfl; linarith [hg.1,ht.2]
    · rintro ⟨j,hj,hed,hxj⟩
      rw [hxlo (hnon hj), hxlo (hnon hu)] at hxj
      exact no_earlier_chosen hyes ((ha j).mp hj).2 hed.symm hxj
    · rintro (h|⟨j,hj,h,_⟩)
      · exact noEdge hu hv h.symm
      · exact noEdge hu ((hc j).mp hj).2 h.symm
  have left (u : Fin n) (hC : u ∉ C) (hA : u ∉ A) : ¬ready u := by
    rintro ⟨_,hlo,hprev⟩
    rw [hxlo hC] at hlo
    obtain ⟨j,hsel,hadj,hlt⟩ := earlier_chosen hg.2.2 (fun h => hA ((ha u).mpr ⟨hlo,h⟩))
    have hj := (ha j).mpr ⟨hlt.le.trans hlo,hsel⟩
    apply hprev; refine ⟨j,hj,hadj.symm,?_⟩
    rw [hxlo (hnon hj),hxlo hC]; exact hlt
  refine ⟨A,fun u => ?_⟩
  change (u ∈ C ↔ ready u ∧ touch u) ∧ (u ∈ A ↔ ready u ∧ ¬touch u)
  by_cases hcu : u ∈ C <;> by_cases hau : u ∈ A <;> grind

private theorem time_in_unit {s : ℝ} : ∀ᵐ t ∂timeLaw s, t ∈ Ioo (0:ℝ) 1 := by
  unfold timeLaw
  apply Filter.Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc, ae_restrict_of_ae (s := Ioc (0:ℝ) 1) (volume.ae_ne 1)] with t ht hne
  exact ⟨ht.1,lt_of_le_of_ne ht.2 hne⟩

private theorem exp_factor {s t a : ℝ} (hs : 1 < s) (ht : 0 < t) (ha : 0 < a) :
    Real.exp (-(s*(Real.log a - Real.log t) - Real.log (s-1))) = |slope s t a| := by
  have h1 := Real.rpow_pos_of_pos ht s
  have h2 := Real.rpow_pos_of_pos ha (-s)
  have h3 : 0 < s-1 := by linarith
  have he : |slope s t a| = (t^s * (s-1)) * a^(-s) := by
    rw [MISPacking.slope, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1.le (by linarith)) h2.le)]
    ring
  rw [he]
  have H : Real.log ((t^s * (s-1)) * a^(-s)) = -(s*(Real.log a - Real.log t) - Real.log (s-1)) := by
    rw [Real.log_mul (mul_pos h1 h3).ne' h2.ne', Real.log_mul h1.ne' h3.ne', Real.log_rpow ht, Real.log_rpow ha]
    ring
  exact H ▸ Real.exp_log (mul_pos (mul_pos h1 h3) h2)

private theorem point_dom (G : SimpleGraph (Fin n)) (v : Fin n) {s t : ℝ} (hs : 1 < s)
    (ht : t ∈ Ioo 0 1) {r : Fin n → ℝ} (hg : GoodRanks v r) :
    -timeEnergy G v s r t ≤ Real.log (1 + Z G v s t r) := by
  classical
  have hz := Z_nn G v s t r
  by_cases hempty : P G v r t = ∅
  · simpa [timeEnergy,hempty] using Real.log_nonneg (by linarith : 1 ≤ 1 + Z G v s t r)
  let C := (P G v r t).erase v
  have hdec := actual_decodes G v hg hs ht (Finset.nonempty_iff_ne_empty.mpr hempty)
  have hhi (i : Fin n) (hi : i ∈ C) : t < r i := by
    have hP := (Finset.mem_erase.mp hi).2
    have ht' : t < tau G r i := (Finset.mem_filter.mp (Finset.mem_inter.mp hP).2).2
    exact ht'.trans_le (tau_bounds G r (good_bounds v hg) i).2
  have hC : v ∉ C := by simp [C]
  have hscore : score G v C s t r = ∏ i ∈ C, |slope s t (r i)| := by
    unfold score
    rw [if_neg hC, if_pos ⟨hhi,hdec⟩]
  have hexp : Real.exp (-timeEnergy G v s r t) = score G v C s t r := by
    rw [hscore, timeEnergy, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => exp_factor hs ht.1 (good_bounds v hg i).1
  apply Real.exp_le_exp.mp
  rw [Real.exp_log (by linarith), hexp]
  have hsco : score G v C s t r ≤ Z G v s t r :=
    Finset.single_le_sum (fun a _ => score_nn G v a s t r) (Finset.mem_univ C)
  linarith

/-- Kiss–Yoshida, Lemma 3.8. -/
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (s : ℝ) (hs : 1 < s) :
    ∃ L₁ : (Fin n → ℝ) → ℝ, Measurable L₁ ∧ (∀ r, 0 ≤ L₁ r) ∧
      (∀ᵐ r ∂forcedLaw v, c s * X G v s r ≤ s * D G v s r + L₁ r) ∧
      ExpBound (forcedLaw v) L₁ 2 := by
  letI := prob_forcedLaw v
  let Λ := fun (r : Fin n → ℝ) (t : ℝ) => Real.log (1 + Z G v s t r)
  have hm : Measurable (Function.uncurry Λ) := Real.measurable_log.comp (measurable_const.add
    (measurable_Z G v s measurable_snd (fun i => (measurable_pi_apply i).comp measurable_fst)))
  refine from_fixed_time G v hs Λ hm (fun r t => Real.log_nonneg (by linarith [Z_nn G v s t r])) ?_ ?_
  · filter_upwards [aego v] with r hg
    filter_upwards [time_in_unit] with t ht
    exact point_dom G v hs ht hg
  · filter_upwards [time_in_unit] with t ht
    calc
      (∫⁻ r, ENNReal.ofReal (Real.exp (Λ r t)) ∂forcedLaw v) =
          ∫⁻ r, 1 + ENNReal.ofReal (Z G v s t r) ∂forcedLaw v := by
        apply lintegral_congr; intro r
        have hZ := Z_nn G v s t r
        simp [Λ,Real.exp_log (by linarith : 0 < 1 + Z G v s t r), ENNReal.ofReal_add zero_le_one hZ]
      _ ≤ 2 := by
        rw [lintegral_add_left measurable_const]
        simp only [lintegral_const, measure_univ, mul_one]
        calc
          _ ≤ (1 : ℝ≥0∞) + 1 := add_le_add le_rfl (weighted_packing G v hs ht)
          _ = 2 := by norm_num

end
end
