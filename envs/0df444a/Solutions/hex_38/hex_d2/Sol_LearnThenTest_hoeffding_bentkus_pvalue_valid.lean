-- Prove2me | solution 1 for LearnThenTest.hoeffding_bentkus_pvalue_valid
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:06:10.536762+00:00
-- url     : https://prove2.me/submissions/6f0f6f22-5371-4f9b-9264-f240d0352dc3

import Mathlib
import Definitions.hex_5a.hex_15.Def_LearnThenTest_Basic

open MeasureTheory ProbabilityTheory Filter

namespace LearnThenTest

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) (L : Fin n → Ω → ℝ)
    (hmeas : ∀ i, Measurable (L i)) (hind : iIndepFun L P)
    (hident : ∀ i, IdentDistrib (L i) (L ⟨0, hn⟩) P P)
    (hL01 : ∀ i ω, L i ω ∈ Set.Icc (0 : ℝ) 1) (α : ℝ) (hα : 0 < α ∧ α < 1)
    (hnull : α < ∫ ω, L ⟨0, hn⟩ ω ∂P) :
    IsValidPValue P (fun ω => hbPValue n α (empRisk (fun i => L i ω))) := by
  classical
  let R := fun ω => empRisk (fun i => L i ω)
  let H := fun r : ℝ => Real.exp (-((n : ℝ) * h1 (min r α) α))
  let B := fun r : ℝ => Real.exp 1 * binomCdf n α (⌈(n : ℝ) * r⌉ : ℝ)
  have rnonneg (ω : Ω) : 0 ≤ R ω :=
    div_nonneg (Finset.sum_nonneg fun i _ => (hL01 i ω).1) (Nat.cast_nonneg _)
  have mgfBound (t : ℝ) (ht : t ≤ 0) (i : Fin n) :
      mgf (L i) P t ≤ 1 + (Real.exp t - 1) * α := by
    have hi : Integrable (L i) P := Integrable.of_bound (hmeas i).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hL01 i ω).1]
        using (hL01 i ω).2)
    have he : Integrable (fun ω => Real.exp (t * L i ω)) P :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => by
        simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg ht (hL01 i ω).1)
    calc
      _ ≤ ∫ ω, 1 + (Real.exp t - 1) * L i ω ∂P := by
        apply integral_mono he ((integrable_const 1).add (hi.const_mul _))
        intro ω
        have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
          (sub_nonneg.mpr (hL01 i ω).2) (hL01 i ω).1 (by ring : 1 - L i ω + L i ω = 1)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
        change Real.exp (t * L i ω) ≤ 1 + (Real.exp t - 1) * L i ω
        rw [mul_comm t]
        linarith
      _ = 1 + (Real.exp t - 1) * (∫ ω, L i ω ∂P) := by
        rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
        simp
      _ ≤ _ := by
        apply add_le_add_right
        apply mul_le_mul_of_nonpos_left
        · rw [(hident i).integral_eq]
          exact hnull.le
        · exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht)
  have chernoff (t a : ℝ) (ht : t ≤ 0) :
      P.real {ω | (∑ i, L i) ω ≤ a} ≤ Real.exp (-t * a) * (1 + (Real.exp t - 1) * α)^n := by
    have hi : Integrable (fun ω => Real.exp (t * (∑ i, L i) ω)) P := by
      apply Integrable.of_bound (by fun_prop) 1
      apply ae_of_all
      intro ω
      simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff,
        Finset.sum_apply]
      exact mul_nonpos_of_nonpos_of_nonneg ht (Finset.sum_nonneg fun i _ => (hL01 i ω).1)
    apply (measure_le_le_exp_mul_mgf a ht hi).trans
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [hind.mgf_sum hmeas Finset.univ]
    simpa using Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => mgf_nonneg (X := L i) (μ := P) (t := t)) (fun i _ => mgfBound t ht i)
  have combine (hH : MonotoneOn H (Set.Ici 0)) (hB : Monotone B)
      (vH : IsValidPValue P (H ∘ R)) (vB : IsValidPValue P (B ∘ R)) :
      IsValidPValue P (fun ω => min (H (R ω)) (B (R ω))) := by
    intro u hu
    by_cases sub : ∀ ω, H (R ω) ≤ u → B (R ω) ≤ u
    · apply le_trans (measure_mono _) (vB u hu)
      intro ω h
      change min (H (R ω)) (B (R ω)) ≤ u at h
      exact (min_le_iff.mp h).elim (sub ω) id
    · push_neg at sub
      obtain ⟨a, ha, hb⟩ := sub
      apply le_trans (measure_mono _) (vH u hu)
      intro ω h
      change min (H (R ω)) (B (R ω)) ≤ u at h
      rcases min_le_iff.mp h with h | h
      · exact h
      · exact (hH (rnonneg ω) (rnonneg a) (le_of_not_ge (fun hle => hb.not_ge ((hB hle).trans h)))).trans ha
  have bmono : Monotone B := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply Finset.sum_le_sum
    intro i hi
    have hc : (⌈(n : ℝ) * a⌉ : ℝ) ≤ (⌈(n : ℝ) * b⌉ : ℝ) := by
      exact_mod_cast Int.ceil_le_ceil (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n))
    have hpos : 0 ≤ (n.choose i : ℝ) * α ^ i * (1 - α) ^ (n - i) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα.1.le _))
        (pow_nonneg (sub_nonneg.mpr hα.2.le) _)
    split_ifs <;> first | exact le_rfl | exact hpos | linarith
  let K := fun x : ℝ => (x * Real.log x - x * Real.log α) +
    ((1-x) * Real.log (1-x) - (1-x) * Real.log (1-α))
  have eqK (x : ℝ) : h1 x α = K x := by
    by_cases hx : x = 0
    · simp [hx, K, h1, Real.log_div one_ne_zero (sub_pos.mpr hα.2).ne']
    by_cases hy : 1-x = 0
    · simp [K, h1, hy, Real.log_div hx hα.1.ne', mul_sub]
    simp [K, h1, Real.log_div hx hα.1.ne', Real.log_div hy (sub_pos.mpr hα.2).ne', mul_sub]
  have anti : AntitoneOn K (Set.Icc 0 α) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x =>
      (Real.log x - Real.log α) - (Real.log (1-x) - Real.log (1-α))) (convex_Icc ..)
    · unfold K
      exact ((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).add
        ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
          ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hy : 0 < 1-x := by linarith [hx.2, hα.2]
      have d := (hasDerivAt_id x).const_sub 1
      convert (((Real.hasDerivAt_mul_log hx.1.ne').sub
        ((hasDerivAt_id x).mul_const (Real.log α))).add
        (((Real.hasDerivAt_mul_log hy.ne').comp x d).sub
          (d.mul_const (Real.log (1-α))))).hasDerivWithinAt using 1 <;> first | rfl | ring
    · intro x hx
      rw [interior_Icc] at hx
      linarith [Real.log_le_log hx.1 hx.2.le,
        Real.log_le_log (sub_pos.mpr hα.2) (sub_le_sub_left hx.2.le 1)]
  have monoH : MonotoneOn H (Set.Ici 0) := by
    intro a ha b hb hab
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    simp only [eqK]
    exact anti ⟨le_min ha hα.1.le, min_le_right ..⟩
      ⟨le_min hb hα.1.le, min_le_right ..⟩ (min_le_min_right α hab)
  have tailPos (x : ℝ) (hx : 0 < x) (hxα : x ≤ α) :
      P.real {ω | R ω ≤ x} ≤ H x := by
    have hy : 0 < 1-x := by linarith [hα.2]
    have hβ := sub_pos.mpr hα.2
    let z := (x / α) / ((1-x)/(1-α))
    have hz : 0 < z := div_pos (div_pos hx hα.1) (div_pos hy hβ)
    have hz1 : z ≤ 1 := by
      apply (div_le_one (div_pos hy hβ)).mpr
      apply (div_le_div_iff₀ hα.1 hβ).mpr
      nlinarith
    have hid : 1 + (z - 1) * α = (1-α)/(1-x) := by
      dsimp [z]
      field_simp [hα.1.ne', hy.ne', hβ.ne']
      <;> ring
    have hs : {ω | R ω ≤ x} = {ω | (∑ i, L i) ω ≤ n*x} := by
      ext ω
      change (∑ i, L i ω) / (n : ℝ) ≤ x ↔ _
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < n))]
      simp [Finset.sum_apply, mul_comm]
    rw [hs]
    apply (chernoff (Real.log z) ((n : ℝ)*x) (Real.log_nonpos hz.le hz1)).trans
    rw [Real.exp_log hz, hid]
    have he : (1-α)/(1-x) = Real.exp (-Real.log ((1-x)/(1-α))) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hy hβ), inv_div]
    rw [he, ← Real.exp_nat_mul, ← Real.exp_add]
    apply (Real.exp_le_exp).mpr
    change _ ≤ -((n : ℝ) * h1 (min x α) α)
    rw [min_eq_left hxα]
    simp only [h1, z, Real.log_div (div_pos hx hα.1).ne' (div_pos hy hβ).ne']
    exact le_of_eq (by ring)
  have contK : Continuous K := ((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).add
      ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub
        ((continuous_const.sub continuous_id).mul continuous_const)))
  have contH : Continuous H := by
    change Continuous (fun r : ℝ => Real.exp (-((n : ℝ) * h1 (min r α) α)))
    simp_rw [eqK]
    exact Real.continuous_exp.comp ((continuous_const.mul
      (contK.comp (continuous_id.min continuous_const))).neg)
  have tail (x : ℝ) (hx : 0 ≤ x) (hxα : x ≤ α) :
      P.real {ω | R ω ≤ x} ≤ H x := by
    rcases hx.eq_or_lt with hx | hx
    · subst x
      apply ge_of_tendsto (contH.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds hα.1)] with y hy hyα
      exact (measureReal_mono (μ := P) (s₁ := {ω | R ω ≤ 0}) (s₂ := {ω | R ω ≤ y}) (fun ω (h : R ω ≤ 0) => (show R ω ≤ y from h.trans (show 0 < y from hy).le))).trans (tailPos y hy hyα)
    · exact tailPos x hx hxα
  have vH : IsValidPValue P (H ∘ R) := by
    intro u hu
    obtain h1 | h1 := hu.2.eq_or_lt
    · simpa [h1] using (prob_le_one (μ := P) (s := {ω | (H ∘ R) ω ≤ u}))
    let S := Set.Icc 0 α ∩ {r | H r ≤ u}
    have hr (ω) (h : H (R ω) ≤ u) : R ω ∈ S := by
      refine ⟨⟨rnonneg ω, ?_⟩, h⟩
      by_contra! hc
      simp [H, min_eq_right hc.le, LearnThenTest.h1, hα.1.ne', (sub_pos.mpr hα.2).ne'] at h
      linarith
    by_cases hS : S.Nonempty
    · obtain ⟨x, hx, hm⟩ := (isCompact_Icc.inter_right (isClosed_le contH continuous_const)).exists_isMaxOn
          hS continuous_id.continuousOn
      apply (measure_mono (t := {ω | R ω ≤ x}) (fun ω h => hm (hr ω h))).trans
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal ((tail x hx.1.1 hx.1.2).trans hx.2)
    · have hem : {ω | (H ∘ R) ω ≤ u} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω h => hS ⟨R ω, hr ω h⟩
      rw [hem, measure_empty]
      exact bot_le
  have discrete (hbin : ∀ k : ℕ, k ≤ n →
      P {ω | (∑ i, L i ω) ≤ k} ≤ ENNReal.ofReal (Real.exp 1 * binomCdf n α k)) :
      IsValidPValue P (B ∘ R) := by
    intro u hu
    let S := (Finset.range (n+1)).filter (fun k : ℕ => Real.exp 1 * binomCdf n α k ≤ u)
    let Kω := fun ω => ⌈(n : ℝ) * R ω⌉₊
    have hsumω (ω) : (n : ℝ) * R ω = ∑ i, L i ω := by
      unfold R empRisk
      field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
    have boundK (ω) : Kω ω ≤ n := by
      apply Nat.ceil_le.mpr
      rw [hsumω]
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hL01 i ω).2
    have key (ω) (h : (B ∘ R) ω ≤ u) : Kω ω ∈ S := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (boundK ω)), ?_⟩
      change Real.exp 1 * binomCdf n α _ ≤ u at h
      simpa only [Kω, natCast_ceil_eq_intCast_ceil (mul_nonneg (Nat.cast_nonneg n) (rnonneg ω))] using h
    by_cases hs : S.Nonempty
    · let k := S.max' hs
      have hk := Finset.mem_filter.mp (S.max'_mem hs)
      apply (measure_mono (t := {ω | (∑ i, L i ω) ≤ k}) _).trans
        ((hbin k (Nat.le_of_lt_succ (Finset.mem_range.mp hk.1))).trans (ENNReal.ofReal_le_ofReal hk.2))
      intro ω h
      change (∑ i, L i ω) ≤ (k : ℝ)
      rw [← hsumω]
      exact (Nat.le_ceil _).trans (by exact_mod_cast S.le_max' _ (key ω h))
    · have hem : {ω | (B ∘ R) ω ≤ u} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω h => hs ⟨_, key ω h⟩
      rw [hem, measure_empty]
      exact bot_le
  apply combine monoH bmono vH
  apply discrete
  intro k hk
  by_cases hlarge : 1 ≤ Real.exp 1 * binomCdf n α k
  · exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlarge)
  by_cases hk0 : k = 0
  · subst k
    have e : {ω | (∑ i, L i ω) ≤ (0 : ℕ)} = {ω | R ω ≤ 0} := by
      ext ω
      simp only [Nat.cast_zero, Set.mem_setOf_eq]
      change (∑ i, L i ω) ≤ (0 : ℝ) ↔ (∑ i, L i ω) / n ≤ 0
      rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < n))]
      simp
    rw [e, ← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    apply (tail 0 le_rfl hα.1.le).trans
    have hB0 : binomCdf n α 0 = (1-α)^n := by
      unfold binomCdf
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    have hH0 : H 0 = (1-α)^n := by
      have h := sub_pos.mpr hα.2
      simp only [H, min_eq_left hα.1.le, h1, zero_mul, zero_add, sub_zero, one_mul,
        one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log h]
    rw [Nat.cast_zero, hB0, hH0]
    exact le_mul_of_one_le_left (pow_nonneg (sub_nonneg.mpr hα.2.le) _)
      (Real.one_le_exp (by norm_num))
  let A := fun (s : Finset (Fin n)) (t : ℝ) (ω : Ω) => max (t - ∑ i ∈ s, L i ω) 0
  let F : ℕ → ℝ → ℝ := Nat.rec (fun t => max t 0) (fun _ f t =>
    (1-α) * f t + α * f (t-1))
  have intA (s t) : Integrable (A s t) P := by
    apply Integrable.of_bound (by unfold A; fun_prop) (max t 0)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ A s t ω from le_max_right _ _)]
    unfold A
    exact max_le_max (sub_le_self _ (Finset.sum_nonneg fun i _ => (hL01 i ω).1)) le_rfl
  have compare (s : Finset (Fin n)) (t : ℝ) : (∫ ω, A s t ω ∂P) ≤ F s.card t := by
    induction s using Finset.induction_on generalizing t with
    | empty => simp [A, F]
    | @insert i s hi ih =>
      let D := fun ω => A s (t-1) ω - A s t ω
      have intD : Integrable D P := (intA s (t-1)).sub (intA s t)
      have intL : Integrable (L i) P := Integrable.of_bound (hmeas i).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs, abs_of_nonneg (hL01 i ω).1] using (hL01 i ω).2)
      have ind : IndepFun D (L i) P := by
        let d := fun z : ℝ => max (t-1-z) 0 - max (t-z) 0
        have h := (hind.indepFun_finsetSum_of_notMem hmeas hi).comp
          (show Measurable d by unfold d; fun_prop) measurable_id
        simpa only [D, A, d, Function.comp_def, Finset.sum_apply, id_eq] using h
      have hD : (∫ ω, D ω ∂P) ≤ 0 := integral_nonpos fun ω => sub_nonpos.mpr
        (max_le_max (by dsimp; linarith) le_rfl)
      have hmean : α ≤ ∫ ω, L i ω ∂P := (hident i).integral_eq.symm ▸ hnull.le
      have hineq (ω : Ω) : A (insert i s) t ω ≤ A s t ω + D ω * L i ω := by
        let z := t - ∑ j ∈ s, L j ω
        have h0 := (hL01 i ω).1
        have h1 := (hL01 i ω).2
        have hA : A s t ω = max z 0 := rfl
        have hB : A s (t-1) ω = max (z-1) 0 := by
          unfold A z
          congr 1
          ring
        unfold D
        rw [hA,hB]
        change max (t - ∑ j ∈ insert i s, L j ω) 0 ≤ _
        rw [Finset.sum_insert hi, show t - (L i ω + ∑ j ∈ s, L j ω) = z - L i ω by dsimp [z]; ring]
        apply max_le
        · nlinarith [mul_le_mul_of_nonneg_right (le_max_left z 0) (sub_nonneg.mpr h1),
            mul_le_mul_of_nonneg_right (le_max_left (z-1) 0) h0]
        · nlinarith [mul_nonneg (le_max_right z 0) (sub_nonneg.mpr h1),
            mul_nonneg (le_max_right (z-1) 0) h0]
      have hb := integral_mono (intA (insert i s) t) ((intA s t).add (ind.integrable_mul intD intL)) hineq
      change _ ≤ ∫ ω, A s t ω + D ω * L i ω ∂P at hb
      rw [integral_add (intA s t) (show Integrable (fun ω => D ω * L i ω) P from ind.integrable_mul intD intL),
        ind.integral_fun_mul_eq_mul_integral intD.aestronglyMeasurable intL.aestronglyMeasurable] at hb
      have hreduce := mul_le_mul_of_nonpos_left hmean hD
      change (∫ ω, A s t ω ∂P) + (∫ ω, D ω ∂P) * (∫ ω, L i ω ∂P) ≥ _ at hb
      rw [Finset.card_insert_of_notMem hi]
      change _ ≤ (1-α) * F s.card t + α * F s.card (t-1)
      have hshift := mul_le_mul_of_nonneg_left (ih (t-1)) hα.1.le
      have hbase := mul_le_mul_of_nonneg_left (ih t) (sub_nonneg.mpr hα.2.le)
      dsimp only [D] at hb hreduce
      rw [integral_sub (intA s (t-1)) (intA s t)] at hb hreduce
      linarith
  have stopLoss (c : ℝ) (hc : 0 < c) :
      c * P.real {ω | (∑ i, L i ω) ≤ k} ≤ F n (k+c) := by
    have hs : {ω | (∑ i, L i ω) ≤ k} ⊆ {ω | c ≤ A Finset.univ (k+c) ω} := by
      intro ω (h : (∑ i, L i ω) ≤ k)
      change c ≤ max ((k:ℝ)+c-∑ i, L i ω) 0
      exact (by linarith : c ≤ (k:ℝ)+c-∑ i, L i ω).trans (le_max_left ..)
    apply (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hs) hc.le).trans
    apply (mul_meas_ge_le_integral_of_nonneg (ae_of_all P (fun ω => le_max_right _ _))
      (intA Finset.univ (k+c)) c).trans
    simpa using compare Finset.univ (k+c)
  suffices hscalar : ∃ c : ℝ, 0 < c ∧ F n (k+c) ≤ c * (Real.exp 1 * binomCdf n α k) by
    obtain ⟨c, hc, h⟩ := hscalar
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left ((stopLoss c hc).trans h) hc)
  let β := 1-α
  have hβ : 0 < β := sub_pos.mpr hα.2
  let G : ℕ → ℤ → ℝ := Nat.rec (fun j => if 0 ≤ j then 1 else 0)
    (fun _ g j => β * g j + α * g (j-1))
  have pascal (m j) : G (m+1) j = β * G m j + α * G m (j-1) := rfl
  have lc (m : ℕ) (a b : ℤ) (hab : a ≤ b) :
      G m a * G m (b+1) ≤ G m (a+1) * G m b := by
    induction m generalizing a b with
    | zero =>
      change (if 0 ≤ a then (1:ℝ) else 0) * (if 0 ≤ b+1 then 1 else 0) ≤
        (if 0 ≤ a+1 then 1 else 0) * (if 0 ≤ b then 1 else 0)
      split_ifs <;> norm_num <;> omega
    | succ m ih =>
      rcases hab.eq_or_lt with h | h
      · subst b; rw [mul_comm]
      have h₁ := ih a b hab
      have h₂ := ih (a-1) (b-1) (by omega)
      have h₃ := ih a (b-1) (by omega)
      have h₄ := ih (a-1) b (by omega)
      simp only [sub_add_cancel] at h₂ h₃ h₄
      simp only [pascal, add_sub_cancel_right]
      nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg β),
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg α),
        mul_le_mul_of_nonneg_left (h₄.trans h₃) (mul_nonneg hβ.le hα.1.le)]
  have spline (m : ℕ) (j : ℤ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
      F m (j+r) = F m j + r * G m j := by
    induction m generalizing j with
    | zero =>
      change max ((j:ℝ)+r) 0 = max (j:ℝ) 0 + r * (if 0 ≤ j then 1 else 0)
      by_cases hj : 0 ≤ j
      · have hj' : (0:ℝ) ≤ j := by exact_mod_cast hj
        rw [if_pos hj, max_eq_left hj', max_eq_left (add_nonneg hj' hr), mul_one]
      · have hj' : (j:ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
        rw [if_neg hj, max_eq_right (by linarith), max_eq_right (by linarith), mul_zero, add_zero]
    | succ m ih =>
      change β * F m (j+r) + α * F m (j+r-1) =
        (β * F m j + α * F m (j-1)) + r * G (m+1) j
      rw [show (j:ℝ)+r-1 = ((j-1:ℤ):ℝ)+r by push_cast; ring, ih j, ih (j-1), pascal]
      push_cast
      ring
  let w := fun m i : ℕ => (m.choose i : ℝ) * α^i * β^(m-i)
  let E := fun m (f : ℕ → ℝ) => ∑ i ∈ Finset.range (m+1), w m i * f i
  have recursion (m : ℕ) (f : ℕ → ℝ) : E (m+1) f = β * E m f + α * E m (fun i => f (i+1)) := by
    have weightStep (i : ℕ) (hi : i ≤ m) : w (m+1) (i+1) = β * w m (i+1) + α * w m i := by
      unfold w
      rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right, pow_succ]
      rcases hi.eq_or_lt with hi | hi
      · subst i
        simp
        ring
      · have he : m-i = m-(i+1)+1 := by omega
        conv_lhs => rw [he, pow_succ]
        ring_nf
        rw [he, pow_succ]
        ring_nf
        rw [Nat.one_add]
    have zero : w (m+1) 0 = β * w m 0 := by simp [w, pow_succ, mul_comm]
    have last : w m (m+1) = 0 := by simp [w]
    have shift : (∑ i ∈ Finset.range (m+1), w m (i+1) * f (i+1)) + w m 0 * f 0 = E m f := by
      rw [← Finset.sum_range_succ' (fun i => w m i * f i), Finset.sum_range_succ, last, zero_mul, add_zero]
    unfold E
    rw [Finset.sum_range_succ' (fun i => w (m+1) i * f i)]
    have e : ∀ i ∈ Finset.range (m+1), w (m+1) (i+1) * f (i+1) =
        β * (w m (i+1) * f (i+1)) + α * (w m i * f (i+1)) := by
      intro i hi
      rw [weightStep i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, zero]
    unfold E at shift
    linear_combination β * shift
  have reprG (m : ℕ) (j : ℤ) : G m j = E m (fun i => if (i:ℤ) ≤ j then 1 else 0) := by
    induction m generalizing j with
    | zero => simp [G, E, w]
    | succ m ih =>
      rw [pascal, recursion, ih, ih]
      congr 2
      apply congrArg (E m)
      funext i
      have he : ((i+1:ℕ) : ℤ) ≤ j ↔ (i:ℤ) ≤ j-1 := by omega
      simp only [he]
  have cdfG (m : ℕ) (j : ℤ) : G m j = binomCdf m α j := by
    rw [reprG]
    unfold E binomCdf
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : (i:ℤ) ≤ j
    · simp [h, show (i:ℝ) ≤ j by exact_mod_cast h, w, β]
    · simp [h, show ¬ (i:ℝ) ≤ j by exact_mod_cast h, w, β]
  let U := G n k
  let V := G n ((k:ℤ)-1)
  have posw (j : ℕ) (hj : j ≤ n) : 0 < w n j :=
    mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hj) (pow_pos hα.1 _)) (pow_pos hβ _)
  have Vpos : 0 < V := by
    unfold V
    rw [reprG]
    unfold E
    have hzero : (0:ℤ) ≤ (k:ℤ)-1 := by omega
    apply lt_of_lt_of_le _ (Finset.single_le_sum (a := 0)
      (fun i (hi : i ∈ Finset.range (n+1)) => mul_nonneg
        (posw i (by simpa using hi)).le (by split <;> norm_num))
      (Finset.mem_range.mpr (Nat.succ_pos n)))
    simpa [hzero, show 1 ≤ k by omega] using posw 0 (Nat.zero_le n)
  have diff : U - V = w n k := by
    unfold U V
    simp only [reprG, E, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ h
      by_cases hle : (i:ℤ) ≤ k
      · simp [hle, show (i:ℤ) ≤ (k:ℤ)-1 by omega]
      · simp [hle, show ¬ (i:ℤ) ≤ (k:ℤ)-1 by omega]
    · simp [hk]
  have hUV : V < U := by linarith [posw k hk]
  have hU := Vpos.trans hUV
  let s := Real.log (U/V)
  have hs : 0 < s := Real.log_pos ((one_lt_div Vpos).mpr hUV)
  have es : Real.exp s = U/V := Real.exp_log (div_pos hU Vpos)
  let M := fun j : ℕ => U * Real.exp (s*((j:ℝ)-k))
  have mk : M k = U := by simp [M]
  have mp (j : ℕ) : 0 ≤ M j := mul_nonneg hU.le (Real.exp_pos _).le
  have mstep (j : ℕ) : M (j+1) = M j * Real.exp s := by
    unfold M
    rw [Nat.cast_succ, show s*((j:ℝ)+1-k) = s*(j-k)+s by ring, Real.exp_add, mul_assoc]
  have envelope (j : ℕ) : G n j ≤ M j := by
    by_cases hj : j ≤ k
    · apply Nat.decreasingInduction (motive := fun j _ => G n j ≤ M j) _ _ hj
      · intro a hak ih
        have h := lc n a ((k:ℤ)-1) (by omega)
        rw [sub_add_cancel] at h
        have he : G n a * (U/V) ≤ G n (a+1 : ℕ) := by
          rw [← mul_div_assoc, div_le_iff₀ Vpos]
          exact_mod_cast h
        rw [mstep, es] at ih
        exact le_of_mul_le_mul_right (he.trans ih) (div_pos hU Vpos)
      · rw [mk]
    · have up (d : ℕ) : G n (k+d : ℕ) ≤ M (k+d) := by
        induction d with
        | zero => simp [mk, U]
        | succ d ih =>
          have h := lc n ((k:ℤ)-1) (k+d) (by omega)
          rw [sub_add_cancel] at h
          have he : G n (k+d+1 : ℕ) ≤ G n (k+d : ℕ) * (U/V) := by
            rw [← mul_div_assoc, le_div_iff₀ Vpos]
            push_cast
            dsimp only [U,V]
            linarith
          exact he.trans (by rw [Nat.add_succ, mstep, es]; exact mul_le_mul_of_nonneg_right ih (div_pos hU Vpos).le)
      simpa [Nat.add_sub_of_le (le_of_not_ge hj)] using up (j-k)
  have fzero (m : ℕ) (x : ℝ) (hx : x ≤ 0) : F m x = 0 := by
    induction m generalizing x with
    | zero => exact max_eq_right hx
    | succ m ih => change β * F m x + α * F m (x-1) = 0; simp [ih x hx, ih (x-1) (by linarith)]
  have piece (j : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
      F n (j+r) = F n j + r * G n j := by exact_mod_cast spline n (j:ℤ) r hr hr1
  have approx (j : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      M j + s * r * M j ≤ M j * Real.exp (s*r) := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*r)) (mp j)]
  have intBound (j : ℕ) : s * F n j ≤ M j := by
    induction j with
    | zero => simpa [fzero n 0 le_rfl] using mp 0
    | succ j ih =>
      rw [Nat.cast_succ, piece j 1 zero_le_one le_rfl, one_mul, mstep]
      have h := approx j 1 zero_le_one
      simp only [mul_one] at h
      nlinarith [mul_le_mul_of_nonneg_left (envelope j) hs.le]
  let x := (k:ℝ) + s⁻¹
  let j := ⌊x⌋₊
  let r := x - j
  have hx : 0 ≤ x := add_nonneg (Nat.cast_nonneg k) (inv_pos.mpr hs).le
  have hr : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hx)
  have hr1 : r ≤ 1 := by dsimp [r,j]; linarith [Nat.lt_floor_add_one x]
  have hjr : (j:ℝ) + r = x := by dsimp [r]; ring
  have bx : s * F n x ≤ M j * Real.exp (s*r) := by
    rw [← hjr, piece j r hr hr1]
    nlinarith [intBound j, mul_le_mul_of_nonneg_left (envelope j) (mul_nonneg hs.le hr),
      approx j r hr]
  have ex : M j * Real.exp (s*r) = U * Real.exp 1 := by
    unfold M
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    have he : s * ((j:ℝ)+r-k) = 1 := by rw [hjr]; dsimp [x]; field_simp; ring
    linarith
  refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
  rw [ex] at bx
  apply le_of_mul_le_mul_left (a := s) _ hs
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul, mul_comm (Real.exp 1)]
  simpa [x, U, cdfG] using bx

end LearnThenTest
