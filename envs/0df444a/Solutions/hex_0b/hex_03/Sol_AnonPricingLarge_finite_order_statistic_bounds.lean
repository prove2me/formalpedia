-- Prove2me | solution 1 for AnonPricingLarge.finite_order_statistic_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:28:24.061662+00:00
-- url     : https://prove2.me/submissions/e2bfca85-3c37-4ad4-9f20-a85085171d93

import Definitions.hex_01.hex_45.Def_AnonPricingLarge_approxOrderStat

open MeasureTheory AnonPricingLarge Set Filter
open scoped ENNReal
noncomputable section

private def truncExp (m : ℕ) (u : ℝ) := ∑ i ∈ Finset.range m, u^i / i.factorial

private lemma term_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => u^(m+1) / (m+1).factorial) (x^m / m.factorial) x := by
  convert (hasDerivAt_pow (m+1) x).div_const ((m+1).factorial : ℝ) using 1 <;> first | rfl | (simp [Nat.factorial_succ]; field_simp)

private lemma trunc_deriv (m : ℕ) (x : ℝ) : HasDerivAt (truncExp (m+1)) (truncExp m x) x := by
  induction m with
  | zero => change HasDerivAt (fun z => truncExp 1 z) (truncExp 0 x) x; simpa [truncExp] using (hasDerivAt_const x (1:ℝ))
  | succ m ih =>
    convert ih.add (term_deriv m x) using 1 <;> first | rfl | (ext; simp [truncExp,Finset.sum_range_succ]) | simp [truncExp,Finset.sum_range_succ]

private lemma trunc_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ truncExp m u := by
  unfold truncExp; positivity

private lemma trunc_mono (m : ℕ) : MonotoneOn (truncExp m) (Ici 0) := by
  intro a ha b hb hab
  unfold truncExp
  gcongr

private lemma trunc_decay (m : ℕ) :
    AntitoneOn (fun z => Real.exp (-z) * truncExp m z) (Ici 0) := by
  cases m with
  | zero => simp [truncExp,AntitoneOn]
  | succ m =>
    have hd (z : ℝ) := ((hasDerivAt_id z).neg.exp).mul (trunc_deriv m z)
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : 0 ≤ z := interior_subset hz
    rw [(hd z).deriv]
    simp [truncExp,Finset.sum_range_succ]
    nlinarith [show 0 ≤ Real.exp (-z) * (z^m / m.factorial) by positivity]

private lemma trunc_step (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    truncExp (m+1) a + b * truncExp m a ≤ truncExp (m+1) (a+b) ∧
    truncExp (m+1) (a+b) ≤ truncExp (m+1) a + (Real.exp b - 1) * truncExp m a := by
  have he (z : ℝ) (hz : a ≤ z) : truncExp m z ≤ Real.exp (z-a) * truncExp m a := by
    have H := trunc_decay m ha (ha.trans hz) hz
    dsimp at H
    calc
      _ = Real.exp z * (Real.exp (-z) * truncExp m z) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp z * (Real.exp (-a) * truncExp m a) := by gcongr
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  have low : MonotoneOn (fun z => truncExp (m+1) z - z * truncExp m a) (Ici a) := by
    have hd (z : ℝ) := (trunc_deriv m z).sub ((hasDerivAt_id z).mul_const (truncExp m a))
    apply monotoneOn_of_deriv_nonneg (convex_Ici a) (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : a ≤ z := interior_subset hz
    rw [(hd z).deriv]
    simpa only [one_mul, sub_nonneg] using trunc_mono m ha (ha.trans hz') hz'
  have high : MonotoneOn (fun z => Real.exp (z-a) * truncExp m a - truncExp (m+1) z) (Ici a) := by
    have hd (z : ℝ) := ((((hasDerivAt_id z).sub_const a).exp).mul_const (truncExp m a)).sub (trunc_deriv m z)
    apply monotoneOn_of_deriv_nonneg (convex_Ici a) (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : a ≤ z := interior_subset hz
    rw [(hd z).deriv]
    simpa only [id_eq, mul_one, sub_nonneg] using he z hz'
  have h1 := low (show a ∈ Ici a by simp) (show a+b ∈ Ici a by simpa using hb) (by linarith)
  have h2 := high (show a ∈ Ici a by simp) (show a+b ∈ Ici a by simpa using hb) (by linarith)
  simp at h1 h2
  exact ⟨by linarith, by linarith⟩

private def eventBelow {n : ℕ} (p : ℝ) (j : ℕ) : Set (Fin n → ℝ) :=
  {v | (∑ i, if p < v i then 1 else 0 : ℕ) < j}

private lemma event_meas {n : ℕ} (p : ℝ) (j : ℕ) : MeasurableSet (eventBelow (n:=n) p j) := by
  apply measurableSet_lt _ measurable_const
  apply Finset.measurable_fun_sum
  intro i _
  apply Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i)) measurable_const measurable_const

private lemma order_repr {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (j : ℕ) (p : ℝ) :
    orderStatCDF F j p = (profileLaw F).real (eventBelow p j) := by
  simp [orderStatCDF, eventBelow, Measure.real, Finset.sum_boole]

private lemma order_step {n : ℕ} (F : Fin (n+1) → ProbabilityMeasure ℝ) (j : ℕ) (p : ℝ) :
    orderStatCDF F (j+1) p =
      (F 0 : Measure ℝ).real (Iic p) * orderStatCDF (fun i => F i.succ) (j+1) p +
      (1-(F 0 : Measure ℝ).real (Iic p)) * orderStatCDF (fun i => F i.succ) j p := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let A := Iic p ×ˢ eventBelow (n:=n) p (j+1)
  let B := Ioi p ×ˢ eventBelow (n:=n) p j
  have hA : MeasurableSet A := measurableSet_Iic.prod (event_meas _ _)
  have hB : MeasurableSet B := measurableSet_Ioi.prod (event_meas _ _)
  have disj : Disjoint A B := by
    apply Set.disjoint_left.2
    intro v hva hvb
    exact not_lt_of_ge (show v.1 ≤ p from hva.1) (show p < v.1 from hvb.1)
  have hevent : eventBelow (n:=n+1) p (j+1) = e ⁻¹' (A ∪ B) := by
    ext v
    change ((∑ i : Fin (n+1), if p < v i then 1 else 0 : ℕ) < j+1) ↔
      (v 0 ≤ p ∧ (∑ i : Fin n, if p < v i.succ then 1 else 0 : ℕ) < j+1) ∨
      (p < v 0 ∧ (∑ i : Fin n, if p < v i.succ then 1 else 0 : ℕ) < j)
    rw [Fin.sum_univ_succ]
    split_ifs with h <;> simp [h, le_of_not_gt, not_le.mpr] <;> omega
  have hpres := measurePreserving_piFinSuccAbove (fun i => (F i : Measure ℝ)) 0
  rw [order_repr, hevent, Measure.real, profileLaw, hpres.measure_preimage (hA.union hB).nullMeasurableSet,
    measure_union disj hB, ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [A,B,Measure.prod_prod,ENNReal.toReal_mul,Fin.zero_succAbove,order_repr,Measure.real,profileLaw]
  have hcomp := probReal_compl_eq_one_sub (μ := (F 0 : Measure ℝ)) (measurableSet_Iic (a:=p))
  simp only [Set.compl_Iic,Measure.real] at hcomp
  rw [hcomp]

private lemma order_zero {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (p : ℝ) :
    orderStatCDF F 0 p = 0 := by simp [orderStatCDF]

private lemma poisson_bounds {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (p δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hF : ∀ i, 1-δ ≤ (F i : Measure ℝ).real (Iic p)) :
    ∃ a : ℝ, 0 ≤ a ∧ orderStatCDF F 1 p = Real.exp (-a) ∧ ∀ j,
    Real.exp (-a) * truncExp j a ≤ orderStatCDF F j p ∧
    orderStatCDF F j p ≤ Real.exp (-a) * truncExp j ((1+4*δ/3)*a) := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp [orderStatCDF,profileLaw]
    · intro j
      cases j <;> simp [orderStatCDF,profileLaw,truncExp,Finset.sum_range_succ']
  | succ n ih =>
    let G (i : Fin n) := F i.succ
    obtain ⟨a,ha,hfirst,H⟩ := ih G (fun i => hF i.succ)
    let P := (F 0 : Measure ℝ).real (Iic p)
    have hP0 : 0 < P := by linarith [hF 0]
    have hP1 : P ≤ 1 := by simpa [P] using (measureReal_mono (μ:=(F 0 : Measure ℝ)) (Set.subset_univ (Iic p)))
    let b := -Real.log P
    have hb : 0 ≤ b := neg_nonneg.mpr (Real.log_nonpos hP0.le hP1)
    have hbP : Real.exp (-b) = P := by simp [b,Real.exp_log hP0]
    have hb' : P * (Real.exp b - 1) = 1 - P := by
      rw [← hbP, mul_sub, ← Real.exp_add]; simp
    let c := 1+4*δ/3
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hratio : 1-P ≤ P*(c*b) := by
      have hb1 : 1-P ≤ b := by dsimp [b]; linarith [Real.log_le_sub_one_of_pos hP0]
      have hcp : 1 ≤ P*c := by
        dsimp [c]
        have := mul_nonneg hδ (sub_nonneg.mpr hδ')
        have Hcp := mul_le_mul_of_nonneg_right (show 1-δ ≤ P from hF 0) hc
        dsimp [c] at Hcp
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hcp hb]
    have hexp : Real.exp (-(a+b)) = P * Real.exp (-a) := by rw [neg_add,Real.exp_add,hbP,mul_comm]
    refine ⟨a+b,add_nonneg ha hb, ?_, ?_⟩
    · rw [order_step (j:=0), order_zero, hexp]
      change P * orderStatCDF G 1 p + _ = _
      rw [hfirst]; ring
    · intro j
      cases j with
      | zero => simp [order_zero,truncExp]
      | succ j =>
        rw [hexp,order_step]
        change _ ≤ P*orderStatCDF G (j+1) p + (1-P)*orderStatCDF G j p ∧ _ ≤ _
        have h1 := trunc_step j ha hb
        have h2 := trunc_step j (mul_nonneg hc ha) (mul_nonneg hc hb)
        have hA := Real.exp_pos (-a)
        have hP := mul_nonneg hP0.le hA.le
        have hleft := add_le_add (mul_le_mul_of_nonneg_left (H (j+1)).1 hP0.le)
           (mul_le_mul_of_nonneg_left (H j).1 (sub_nonneg.mpr hP1))
        have hright := add_le_add (mul_le_mul_of_nonneg_left (H (j+1)).2 hP0.le)
           (mul_le_mul_of_nonneg_left (H j).2 (sub_nonneg.mpr hP1))
        constructor
        · apply le_trans _ hleft
          calc
            _ ≤ _ := mul_le_mul_of_nonneg_left h1.2 hP
            _ = _ := by rw [← hb']; ring
        · apply hright.trans
          change _ ≤ P*Real.exp (-a)*truncExp (j+1) (c*(a+b))
          rw [mul_add]
          apply le_trans _ (mul_le_mul_of_nonneg_left h2.1 hP)
          have Hm := mul_le_mul_of_nonneg_right hratio (mul_nonneg hA.le (trunc_nonneg j (mul_nonneg hc ha)))
          linarith

theorem solution (n : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (j : ℕ) (δ p : ℝ)
    (hj : 1 ≤ j) (hδ : 0 ≤ δ) (hsmall : δ ≤ 1 / (4*(j:ℝ)))
    (hF : ∀ i, 1-δ ≤ (F i : Measure ℝ).real (Iic p)) :
    (1-δ*j)*approxOrderStat F j p ≤ orderStatCDF F j p ∧
    orderStatCDF F j p ≤ (1+2*δ*j)*approxOrderStat F j p := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hdj := (le_div_iff₀ (by positivity : 0 < 4*(j:ℝ))).mp hsmall
  have hδ' : δ ≤ 1/4 := by nlinarith [mul_le_mul_of_nonneg_left hj' hδ]
  obtain ⟨a,ha,h1,H⟩ := poisson_bounds F p δ hδ hδ' hF
  have happ : approxOrderStat F j p = Real.exp (-a)*truncExp j a := by
    simp [approxOrderStat,h1,Real.exp_ne_zero,truncExp]
  rw [happ]
  refine ⟨le_trans ?_ (H j).1, (H j).2.trans ?_⟩
  · exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (trunc_nonneg _ ha)) (by nlinarith)
  let c := 1+4*δ/3
  have hc : 1 ≤ c := by dsimp [c]; linarith
  have hpow : c^j ≤ 1+2*δ*j := by
    calc
      c^j ≤ (Real.exp (4*δ/3))^j := by
        apply pow_le_pow_left₀ (by linarith) _; dsimp [c]; linarith [Real.add_one_le_exp (4*δ/3)]
      _ = Real.exp (j*(4*δ/3)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_bound_div_one_sub_of_interval (by positivity) (by nlinarith : (j:ℝ)*(4*δ/3)<1)
      _ ≤ _ := by
        apply (div_le_iff₀ (by nlinarith : 0 < 1-(j:ℝ)*(4*δ/3))).2
        nlinarith [mul_nonneg (mul_nonneg hδ (by positivity : 0 ≤ (j:ℝ))) (sub_nonneg.mpr hdj)]
  have hsum : truncExp j (c*a) ≤ (1+2*δ*j)*truncExp j a := by
    unfold truncExp; rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [mul_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hc (Finset.mem_range.mp ht).le).trans hpow) (by positivity)
  calc
    _ ≤ Real.exp (-a) * ((1+2*δ*j)*truncExp j a) := mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = _ := by ring
