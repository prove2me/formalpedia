-- Prove2me | solution 1 for MetricMinTest.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T13:41:15.952616+00:00
-- url     : https://prove2.me/submissions/6f415029-b89e-4115-ab62-733e0dd233ca

import Definitions.hex_d7.hex_50.Def_MetricMinTest_oneStreamStat
import Definitions.hex_0d.hex_81.Def_MetricMinTest_oneStreamTime
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Integration
set_option autoImplicit false

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest.OneStreamCore

theorem indep_lintegral_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ENNReal} (hx : Measurable X) (hy : Measurable Y)
    (h : IndepFun X Y μ) :
    (∫⁻ ω, X ω * Y ω ∂μ)=(∫⁻ ω, X ω ∂μ)*(∫⁻ ω, Y ω ∂μ) := by
  let m := hx.prodMk hy
  rw [←lintegral_map (f:=fun p : ENNReal×ENNReal => p.1*p.2) (measurable_fst.mul measurable_snd) m,
    h.map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable]
  letI : IsProbabilityMeasure (μ.map X) := ⟨by rw [Measure.map_apply hx MeasurableSet.univ]; simp⟩
  letI : IsProbabilityMeasure (μ.map Y) := ⟨by rw [Measure.map_apply hy MeasurableSet.univ]; simp⟩
  have E := lintegral_prod_mul (μ:=μ.map X) (ν:=μ.map Y) (f:=id) (g:=id)
    aemeasurable_id aemeasurable_id
  simp only [id_eq] at E
  rw [E]
  exact congrArg₂ (·*·) (lintegral_map (f:=id) measurable_id hx)
    (lintegral_map (f:=id) measurable_id hy)

noncomputable def stoppedProduct {Ω : Type*} (B : ENNReal) (x : ℕ → Ω → ENNReal) :
    ℕ → Ω → ENNReal
  | 0 => fun _ => 1
  | n+1 => fun ω =>
      let y := stoppedProduct B x n ω
      if B ≤ y then y else y*x n ω

theorem stoppedProduct_measurable {Ω : Type*} [MeasurableSpace Ω] (B : ENNReal)
    {x : ℕ → Ω → ENNReal} (hx : ∀ n, Measurable (x n)) (n : ℕ) :
    Measurable (stoppedProduct B x n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact ih.ite (measurableSet_le measurable_const ih) (ih.mul (hx n))

theorem stoppedProduct_raw_if_below {Ω : Type*} (B : ENNReal) (x : ℕ → Ω → ENNReal)
    (ω : Ω) (n : ℕ) (h : stoppedProduct B x n ω < B) :
    stoppedProduct B x n ω = ∏ t ∈ Finset.range n, x t ω := by
  induction n with
  | zero => simp [stoppedProduct]
  | succ n ih =>
    by_cases H : B≤ stoppedProduct B x n ω
    · have R : stoppedProduct B x (n+1) ω = stoppedProduct B x n ω := by simp [stoppedProduct,H]
      exact ((not_lt_of_ge H) (R ▸ h)).elim
    · change (if B≤ stoppedProduct B x n ω then stoppedProduct B x n ω
          else stoppedProduct B x n ω*x n ω) = _
      rw [if_neg H,ih (lt_of_not_ge H),Finset.prod_range_succ]

theorem stoppedProduct_stays_above {Ω : Type*} (B : ENNReal) (x : ℕ → Ω → ENNReal)
    (ω : Ω) {s n : ℕ} (hs : s≤ n) (h : B≤ stoppedProduct B x s ω) :
    B≤ stoppedProduct B x n ω := by
  induction n, hs using Nat.le_induction with
  | base => exact h
  | succ n hn ih => simpa [stoppedProduct,ih] using ih

theorem stoppedProduct_has_crossed {Ω : Type*} (B : ENNReal) (x : ℕ → Ω → ENNReal)
    (ω : Ω) {s n : ℕ} (hs : s≤ n) (h : B≤ ∏ t ∈ Finset.range s, x t ω) :
    B≤ stoppedProduct B x n ω := by
  apply stoppedProduct_stays_above B x ω hs
  by_contra! R
  rw [stoppedProduct_raw_if_below B x ω s R] at R
  exact not_lt_of_ge h R

theorem stoppedProduct_lintegral_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : ENNReal) {x : ℕ → Ω → ENNReal} (hx : ∀ n, Measurable (x n))
    (hm : ∀ n, (∫⁻ ω, x n ω ∂μ) ≤ 1) (hi : ∀ n, IndepFun (stoppedProduct B x n) (x n) μ)
    (n : ℕ) : (∫⁻ ω, stoppedProduct B x n ω ∂μ)≤ 1 := by
  classical
  induction n with
  | zero => simp [stoppedProduct]
  | succ n ih =>
    let Y := stoppedProduct B x n
    let upper (y : ENNReal) := if B≤ y then y else 0
    let lower (y : ENNReal) := if B≤ y then 0 else y
    have Up : Measurable upper := measurable_id.ite measurableSet_Ici measurable_const
    have Lo : Measurable lower := measurable_const.ite measurableSet_Ici measurable_id
    have YM : Measurable Y := stoppedProduct_measurable B hx n
    have UA : Measurable (fun ω => upper (Y ω)) := Up.comp YM
    have LA : Measurable (fun ω => lower (Y ω)) := Lo.comp YM
    have H (ω : Ω) : stoppedProduct B x (n+1) ω = upper (Y ω)+lower (Y ω)*x n ω := by
      change (if B≤ Y ω then Y ω else Y ω*x n ω) = _
      by_cases Z : B≤ Y ω <;> simp [upper,lower,Z]
    have K (ω : Ω) : upper (Y ω)+lower (Y ω)=Y ω := by
      by_cases Z : B≤ Y ω <;> simp [upper,lower,Z]
    have I : IndepFun (fun ω => lower (Y ω)) (x n) μ :=
      (hi n).comp Lo measurable_id
    simp_rw [H]
    rw [lintegral_add_left UA,indep_lintegral_mul LA (hx n) I]
    calc
      _ ≤ (∫⁻ ω, upper (Y ω) ∂μ)+(∫⁻ ω, lower (Y ω) ∂μ)*1 :=
        add_le_add_right (mul_le_mul_right (hm n) _) _
      _ = (∫⁻ ω, Y ω ∂μ) := by rw [mul_one,←lintegral_add_left UA]; simp_rw [K]
      _ ≤ 1 := ih

theorem finite_product_crossing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : ENNReal) (hB0 : B≠0) (hBt : B≠∞)
    {x : ℕ → Ω → ENNReal} (hx : ∀ n, Measurable (x n))
    (hm : ∀ n, (∫⁻ ω, x n ω ∂μ)≤ 1) (hi : ∀ n, IndepFun (stoppedProduct B x n) (x n) μ) (N : ℕ) :
    μ {ω | ∃ t ≤ N, B ≤ ∏ s ∈ Finset.range t, x s ω} ≤ 1/B := by
  refine (measure_mono (t:={ω | B≤ stoppedProduct B x N ω}) ?_).trans ?_
  · intro ω h
    obtain ⟨t,ht,hc⟩ := h
    exact stoppedProduct_has_crossed B x ω ht hc
  · have H := meas_ge_le_lintegral_div (μ:=μ) (stoppedProduct_measurable B hx N).aemeasurable hB0 hBt
    refine H.trans ?_
    simpa only [div_eq_mul_inv] using mul_le_mul_left (stoppedProduct_lintegral_le_one B hx hm hi N) B⁻¹

end MetricMinTest.OneStreamCore
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace MetricMinTest.OneStream
open OneStreamCore

noncomputable def inc (η a x : ℝ) : ℝ := η*(x-a)-η^2/2

theorem stat_sum (η a : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oneStreamStat η a x n = ∑ t ∈ Finset.range n, inc η a (x t) := by
  induction n with
  | zero => simp [oneStreamStat]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    unfold oneStreamStat inc
    rw [Finset.sum_range_succ, Nat.cast_succ]
    ring

theorem stat_succ (η a : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oneStreamStat η a x (n+1) = oneStreamStat η a x n + inc η a (x n) := by
  simp only [stat_sum,Finset.sum_range_succ]

theorem stat_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (η a : ℝ) (n : ℕ) :
    Measurable (fun ω => oneStreamStat η a (fun t => X t ω) n) := by
  simp_rw [stat_sum]
  apply Finset.measurable_fun_sum
  intro t _
  unfold inc
  fun_prop

def Hit (η a β : ℝ) (x : ℕ → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ β ≤ oneStreamStat η a x k

theorem time_from_first (η a β : ℝ) (x : ℕ → ℝ) (h : ∃ k, Hit η a β x k) :
    oneStreamTime η a β x = (Nat.find h : ℕ∞) := by
  classical
  unfold oneStreamTime
  exact le_antisymm ((iInf_le _ (Nat.find h)).trans (iInf_le _ (Nat.find_spec h)))
    (le_iInf fun k => le_iInf fun hk => by exact_mod_cast Nat.find_min' h hk)

theorem time_top (η a β : ℝ) (x : ℕ → ℝ) (h : ¬∃ k, Hit η a β x k) :
    oneStreamTime η a β x = ⊤ := by
  unfold oneStreamTime
  exact top_le_iff.mp (le_iInf fun k => le_iInf fun hk => (h ⟨k,hk⟩).elim)

theorem time_le_iff (η a β : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    oneStreamTime η a β x ≤ n ↔ ∃ k ≤ n, Hit η a β x k := by
  classical
  by_cases H : ∃ k, Hit η a β x k
  · rw [time_from_first η a β x H]
    constructor
    · intro h
      exact ⟨Nat.find H,by exact_mod_cast h,Nat.find_spec H⟩
    · rintro ⟨k,hk,h⟩
      exact_mod_cast (Nat.find_min' H h).trans hk
  · rw [time_top η a β x H]
    constructor
    · intro K
      exact ((not_le_of_gt (show (n : ℕ∞) < ⊤ by simp)) K).elim
    · rintro ⟨k,_,hk⟩
      exact (H ⟨k,hk⟩).elim

noncomputable def cappedTime (η a β : ℝ) (x : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, Hit η a β x k then min (Nat.find h) N else N

theorem cap_cast (η a β : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    (cappedTime η a β x N : ℕ∞) = min (oneStreamTime η a β x) N := by
  classical
  unfold cappedTime
  split
  · rw [time_from_first _ _ _ _ (by assumption)]
    have M : Monotone (fun k : ℕ => (k : ℕ∞)) := fun i j h => ENat.natCast_le_natCast.mpr h
    exact M.map_min
  · rw [time_top _ _ _ _ (by assumption),min_eq_right le_top]

theorem cap_le (η a β : ℝ) (x : ℕ → ℝ) (N : ℕ) : cappedTime η a β x N ≤ N := by
  have H := (cap_cast η a β x N).le.trans (min_le_right _ _)
  exact_mod_cast H

theorem cap_gt_iff (η a β : ℝ) (x : ℕ → ℝ) {k N : ℕ} (hk : k < N) :
    k < cappedTime η a β x N ↔ ¬∃ u ≤ k, Hit η a β x u := by
  rw [← time_le_iff]
  have H : ((k : ℕ) : ℕ∞) < (cappedTime η a β x N : ℕ∞) ↔
      k < cappedTime η a β x N := ENat.natCast_lt_natCast
  rw [← H,cap_cast,lt_min_iff,not_le]
  have hn : (k : ℕ∞) < N := by exact_mod_cast hk
  simp [hn]

theorem capped_stat_upper (η a β : ℝ) (ha : 0 ≤ a) (hη : 0 < η) (hβ : 0 < β)
    (x : ℕ → ℝ) (hx : ∀ n,x n ≤ 1) (N : ℕ) :
    oneStreamStat η a x (cappedTime η a β x N) ≤ β + η := by
  classical
  let k := cappedTime η a β x N
  have hk := cap_le η a β x N
  cases E : k with
  | zero =>
    change oneStreamStat η a x k ≤ _
    rw [E]
    simpa [oneStreamStat] using (show 0 ≤ β+η by linarith)
  | succ m =>
    have Hm : m < cappedTime η a β x N := by change m < k; omega
    have Hn : m < N := Hm.trans_le hk
    have no := (cap_gt_iff η a β x Hn).mp Hm
    have S : oneStreamStat η a x m < β := by
      cases m with
      | zero => simpa [oneStreamStat] using hβ
      | succ m =>
        by_contra! h
        exact no ⟨m+1,le_rfl,by omega,h⟩
    have I : inc η a (x m) ≤ η := by
      unfold inc
      have hh := mul_le_mul_of_nonneg_left (show x m - a ≤ 1 by linarith [hx m]) hη.le
      nlinarith
    change oneStreamStat η a x k ≤ _
    rw [E,stat_succ]
    linarith

end MetricMinTest.OneStream
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false
namespace MetricMinTest.OneStream
open OneStreamCore

theorem finite_past_indep {Ω : Type*} {Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {X : ℕ → Ω → Y} (hX : ∀ t, Measurable (X t))
    (hind : iIndepFun X μ) (n : ℕ) :
    IndepFun (fun ω (t : Fin n) => X t ω) (X n) μ := by
  let A := Finset.range n
  let B : Finset ℕ := {n}
  have HH : Disjoint A B := by simp [A,B]
  let f (z : A → Y) (t : Fin n) := z ⟨t,Finset.mem_range.mpr t.isLt⟩
  let g (z : B → Y) := z ⟨n,Finset.mem_singleton_self n⟩
  have mf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have mg : Measurable g := measurable_pi_apply _
  exact (hind.indepFun_finset A B HH hX).comp mf mg

noncomputable def pastProduct (B : ENNReal) : (n : ℕ) → (Fin n → ENNReal) → ENNReal
  | 0 => fun _ => 1
  | n+1 => fun x =>
    let y := pastProduct B n (fun i => x i.castSucc)
    if B ≤ y then y else y*x (Fin.last n)

theorem pastProduct_meas (B : ENNReal) (n : ℕ) : Measurable (pastProduct B n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let F (x : Fin (n+1) → ENNReal) (i : Fin n) := x i.castSucc
    have H : Measurable F := measurable_pi_lambda _ fun _ => measurable_pi_apply _
    exact (ih.comp H).ite (measurableSet_le measurable_const (ih.comp H))
      ((ih.comp H).mul (measurable_pi_apply (Fin.last n)))

theorem pastProduct_realizes {Ω : Type*} (B : ENNReal) (x : ℕ → Ω → ENNReal) (ω : Ω)
    (n : ℕ) : stoppedProduct B x n ω = pastProduct B n (fun t => x t ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stoppedProduct,pastProduct,Fin.val_castSucc,Fin.val_last,←ih]

noncomputable def pulse (η a s x : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (s * inc η a x))

theorem pulse_measurable (η a s : ℝ) : Measurable (pulse η a s) := by
  unfold pulse inc
  fun_prop

theorem pulse_product (η a s : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (∏ t ∈ Finset.range n, pulse η a s (x t)) =
      ENNReal.ofReal (Real.exp (s * oneStreamStat η a x n)) := by
  induction n with
  | zero => simp [oneStreamStat]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, pulse,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add,stat_succ,mul_add]

theorem pulse_mgf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hunit : ∀ᵐ ω ∂μ, Y ω ∈ Icc (-1:ℝ) 1)
    {m : ℝ} (hm : ∫ ω,Y ω ∂μ = m) (η a s : ℝ) :
    (∫⁻ ω, pulse η a s (Y ω) ∂μ) ≤
      ENNReal.ofReal (Real.exp (s*(η*(m-a)-η^2/2)+(s*η)^2/2)) := by
  have H := hasSubgaussianMGF_of_mem_Icc (X := Y) hY.aemeasurable hunit
  have HI := H.integrable_exp_mul (s*η)
  have HB := H.mgf_le (s*η)
  have C : (‖(1:ℝ) - (-1)‖₊ / 2)^2 = (1:ℝ≥0) := by norm_num
  rw [C] at HB
  dsimp only [mgf] at HB
  simp only [hm,NNReal.coe_one,one_mul] at HB HI
  let b := s*(η*(m-a)-η^2/2)
  have E (ω : Ω) : Real.exp (s*inc η a (Y ω)) =
      Real.exp b * Real.exp ((s*η)*(Y ω-m)) := by
    rw [← Real.exp_add]
    congr 1
    unfold b inc
    ring
  unfold pulse
  simp_rw [E]
  rw [← ofReal_integral_eq_lintegral_ofReal (HI.const_mul _) (ae_of_all _ fun _ =>
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),integral_const_mul,Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left HB (Real.exp_pos _).le)

theorem pulse_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hunit : ∀ᵐ ω ∂μ, Y ω ∈ Icc (-1:ℝ) 1)
    {m : ℝ} (hm : ∫ ω,Y ω ∂μ = m) {η a : ℝ} (hη : 0 ≤ η) (hN : m ≤ a) :
    (∫⁻ ω, pulse η a 1 (Y ω) ∂μ) ≤ 1 := by
  refine (pulse_mgf μ hY hunit hm η a 1).trans ?_
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_one_iff.mpr
  have F := mul_nonpos_of_nonneg_of_nonpos hη (sub_nonpos.mpr hN)
  simp only [one_mul]
  linarith

theorem pulse_pos_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hunit : ∀ᵐ ω ∂μ, Y ω ∈ Icc (-1:ℝ) 1)
    {m : ℝ} (hm : ∫ ω,Y ω ∂μ = m) {η a : ℝ} (hη : 0 ≤ η) (hP : a+η ≤ m) :
    (∫⁻ ω, pulse η a (-1/4) (Y ω) ∂μ) ≤ ENNReal.ofReal (Real.exp (-3*η^2/32)) := by
  refine (pulse_mgf μ hY hunit hm η a (-1/4)).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have F := mul_nonneg hη (show 0 ≤ m-a-η by linarith)
  nlinarith only [F]

theorem null_pass {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X μ)
    (hunit : ∀ t, ∀ᵐ ω ∂μ, X t ω ∈ Icc (-1:ℝ) 1) {m : ℝ} (hm : ∀ t, ∫ ω,X t ω ∂μ = m)
    {η a : ℝ} (hη : 0 ≤ η) (hN : m ≤ a) (β : ℝ) (N : ℕ) :
    μ {ω | ∃ t ≤ N, β ≤ oneStreamStat η a (fun k => X k ω) t} ≤ ENNReal.ofReal (Real.exp (-β)) := by
  let B := ENNReal.ofReal (Real.exp β)
  let W (t : ℕ) (ω : Ω) := pulse η a 1 (X t ω)
  have hW (t : ℕ) : Measurable (W t) := (pulse_measurable η a 1).comp (hX t)
  have hI : iIndepFun W μ := hind.comp (fun _ => pulse η a 1) (fun _ => pulse_measurable η a 1)
  have indep (n : ℕ) : IndepFun (stoppedProduct B W n) (W n) μ := by
    have H := (finite_past_indep hW hI n).comp (pastProduct_meas B n) measurable_id
    have E : stoppedProduct B W n = (pastProduct B n) ∘ (fun ω (t : Fin n) => W t ω) := by
      funext ω
      exact pastProduct_realizes B W ω n
    simpa only [E,Function.id_comp] using H
  have R := finite_product_crossing (μ := μ) B (ENNReal.ofReal_pos.mpr (Real.exp_pos β)).ne'
    ENNReal.ofReal_ne_top hW (fun n => pulse_null μ (hX n) (hunit n) (hm n) hη hN) indep N
  refine (measure_mono ?_).trans (R.trans_eq ?_)
  · rintro ω ⟨n,hn,hs⟩
    refine ⟨n,hn,?_⟩
    rw [show (∏ t ∈ Finset.range n, W t ω) = ENNReal.ofReal (Real.exp (1 * oneStreamStat η a (fun k => X k ω) n))
      from pulse_product η a 1 _ n,one_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hs)
  · unfold B
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_div_of_pos (Real.exp_pos β),one_div,Real.exp_neg]

theorem pos_fail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X μ)
    (hunit : ∀ t, ∀ᵐ ω ∂μ, X t ω ∈ Icc (-1:ℝ) 1) {m : ℝ} (hm : ∀ t, ∫ ω,X t ω ∂μ = m)
    {η a : ℝ} (hη : 0 ≤ η) (hP : a+η ≤ m) {β ε : ℝ} (N : ℕ) (hε : 0 < ε)
    (hcap : max (4*β) (32*Real.log (1/ε)) ≤ (N:ℝ)*η^2) :
    μ {ω | oneStreamStat η a (fun k => X k ω) N < β} ≤ ENNReal.ofReal ε := by
  let B := ENNReal.ofReal (Real.exp (-β/4))
  let W (t : ℕ) (ω : Ω) := pulse η a (-1/4) (X t ω)
  let F (ω : Ω) := ∏ t ∈ Finset.range N, W t ω
  have hW (t : ℕ) : Measurable (W t) := (pulse_measurable η a _).comp (hX t)
  have hI : iIndepFun W μ := hind.comp (fun _ => pulse η a (-1/4)) (fun _ => pulse_measurable η a _)
  have hF : Measurable F := Finset.measurable_fun_prod _ fun i _ => hW i
  have expBound : (∫⁻ ω, F ω ∂μ) ≤ ENNReal.ofReal (Real.exp ((N:ℝ)*(-3*η^2/32))) := by
    unfold F
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ W hI hW]
    have H := Finset.prod_le_prod' (s := Finset.range N) fun t _ => pulse_pos_tail μ (hX t) (hunit t) (hm t) hη hP
    refine H.trans_eq ?_
    rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
  calc
    _ ≤ μ {ω | B ≤ F ω} := by
      apply measure_mono
      intro ω h
      change B ≤ F ω
      rw [show F ω = ENNReal.ofReal (Real.exp ((-1/4) * oneStreamStat η a (fun k => X k ω) N))
        from pulse_product η a (-1/4) _ N]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by change _ < β at h; linarith))
    _ ≤ (∫⁻ ω, F ω ∂μ)/B := meas_ge_le_lintegral_div hF.aemeasurable
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
    _ ≤ _ := by
      have Z : (∫⁻ ω, F ω ∂μ) / B ≤ ENNReal.ofReal (Real.exp ((N:ℝ)*(-3*η^2/32))) / B := by
        simpa only [div_eq_mul_inv] using mul_le_mul_left expBound B⁻¹
      refine Z.trans ?_
      unfold B
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
      apply ENNReal.ofReal_le_ofReal
      rw [← Real.exp_log hε]
      apply Real.exp_le_exp.mpr
      have A := (le_max_left (4*β) (32*Real.log (1/ε))).trans hcap
      have D := (le_max_right (4*β) (32*Real.log (1/ε))).trans hcap
      rw [one_div,Real.log_inv] at D
      linarith

end MetricMinTest.OneStream
end

section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
set_option autoImplicit false
namespace MetricMinTest.OneStream
open OneStreamCore

noncomputable def flag (η a β : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  if ∃ k ≤ n, Hit η a β x k then 0 else 1

theorem flag_measurable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (η a β : ℝ) (n : ℕ) :
    Measurable (fun ω => flag η a β (fun t => X t ω) n) := by
  let S : ℕ → Set Ω := fun k => {ω | β ≤ oneStreamStat η a (fun t => X t ω) k}
  have H : {ω | ∃ k ≤ n, Hit η a β (fun t => X t ω) k} = ⋃ k, ⋃ (_ : k ≤ n ∧ 1 ≤ k), S k := by
    ext ω
    simp [Hit,S,and_assoc]
  unfold flag
  apply measurable_const.ite _ measurable_const
  rw [H]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (stat_measurable hX η a k)

theorem flag_local (η a β : ℝ) (x y : ℕ → ℝ) (n : ℕ) (h : ∀ t < n, x t = y t) :
    flag η a β x n = flag η a β y n := by
  have E (k : ℕ) (hk : k ≤ n) : oneStreamStat η a x k = oneStreamStat η a y k := by
    simp only [stat_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [h t ((Finset.mem_range.mp ht).trans_le hk)]
  have he : (∃ k ≤ n, Hit η a β x k) ↔ ∃ k ≤ n, Hit η a β y k := by
    constructor <;> rintro ⟨k,hk,h1,h2⟩
    · exact ⟨k,hk,h1,E k hk ▸ h2⟩
    · exact ⟨k,hk,h1,(E k hk).symm ▸ h2⟩
  simp [flag,he]

noncomputable def fillVector {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then a ⟨k,hk⟩ else 0

theorem flag_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X μ)
    (η a β : ℝ) (n : ℕ) :
    IndepFun (fun ω => flag η a β (fun t => X t ω) n) (fun ω => inc η a (X n ω)) μ := by
  let F (z : Fin n → ℝ) := flag η a β (fillVector z) n
  have m (k : ℕ) : Measurable (fun z : Fin n → ℝ => fillVector z k) := by
    by_cases h : k < n
    · rw [show (fun z : Fin n → ℝ => fillVector z k) = fun z => z ⟨k,h⟩ by
        funext z; simp [fillVector,h]]
      exact measurable_pi_apply (⟨k,h⟩ : Fin n)
    · rw [show (fun z : Fin n → ℝ => fillVector z k) = fun _ => 0 by
        funext z; simp [fillVector,h]]
      exact measurable_const
  have Fm : Measurable F := flag_measurable m η a β n
  have incM : Measurable (inc η a) := by unfold inc; fun_prop
  have H := (finite_past_indep hX hind n).comp Fm incM
  have E : (fun ω => flag η a β (fun t => X t ω) n) =
      F ∘ (fun ω (t : Fin n) => X t ω) := by
    funext ω
    apply flag_local
    intro t ht
    simp [fillVector,ht]
  rw [E]
  exact H

theorem flag_eq_before (η a β : ℝ) (x : ℕ → ℝ) {k N : ℕ} (hk : k < N) :
    flag η a β x k = if k < cappedTime η a β x N then 1 else 0 := by
  unfold flag
  by_cases H : ∃ t ≤ k, Hit η a β x t
  · rw [if_pos H,if_neg (fun h => (cap_gt_iff η a β x hk).mp h H)]
  · rw [if_neg H,if_pos ((cap_gt_iff η a β x hk).mpr H)]

theorem flag_sum (η a β : ℝ) (x : ℕ → ℝ) (N : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.range N, flag η a β x k * g k) = ∑ k ∈ Finset.range (cappedTime η a β x N), g k := by
  let m := cappedTime η a β x N
  have hm := cap_le η a β x N
  have E : (∑ k ∈ Finset.range N, flag η a β x k * g k) =
        ∑ k ∈ Finset.range N, if k < m then g k else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [flag_eq_before η a β x (Finset.mem_range.mp hk)]
    change (ite (k < m) _ _ : ℝ) * g k = _
    split <;> simp
  rw [E]
  calc
    _ = ∑ k ∈ Finset.range m, if k < m then g k else 0 := by
      symm
      apply Finset.sum_subset (Finset.range_subset_range.mpr hm)
      intro k _ h
      rw [if_neg (by simpa only [Finset.mem_range] using h)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k h
      rw [if_pos (Finset.mem_range.mp h)]

theorem integrable_bounded_stream {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hunit : ∀ᵐ ω ∂μ, Y ω ∈ Icc (-1:ℝ) 1) : Integrable Y μ := by
  refine (integrable_const (1 : ℝ)).mono' hY.aestronglyMeasurable ?_
  filter_upwards [hunit] with ω H
  exact Real.norm_eq_abs _ ▸ abs_le.mpr H

theorem flag_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (η a β : ℝ) (n : ℕ) :
    Integrable (fun ω => flag η a β (fun t => X t ω) n) μ := by
  apply integrable_bounded_stream μ (flag_measurable hX η a β n)
  exact ae_of_all _ (fun ω => by unfold flag; split <;> norm_num)

theorem flag_increment_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hunit : ∀ t, ∀ᵐ ω ∂μ, X t ω ∈ Icc (-1:ℝ) 1) (η a β : ℝ) (n : ℕ) :
    Integrable (fun ω => flag η a β (fun t => X t ω) n * inc η a (X n ω)) μ := by
  have H := integrable_bounded_stream μ (hX n) (hunit n)
  have HI : Integrable (fun ω => inc η a (X n ω)) μ := by
    unfold inc
    exact ((H.sub (integrable_const _)).const_mul _).sub (integrable_const _)
  let A := {ω : Ω | flag η a β (fun t => X t ω) n = 1}
  have Am : MeasurableSet A := (flag_measurable hX η a β n) (measurableSet_singleton _)
  have E : (fun ω => flag η a β (fun t => X t ω) n * inc η a (X n ω)) =
      A.indicator (fun ω => inc η a (X n ω)) := by
    funext ω
    unfold A
    by_cases hh : ∃ k ≤ n, Hit η a β (fun t => X t ω) k <;> simp [flag,hh,Set.indicator]
  rw [E]
  exact HI.indicator Am

theorem stopped_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X μ)
    (hunit : ∀ t, ∀ᵐ ω ∂μ, X t ω ∈ Icc (-1:ℝ) 1) {m : ℝ} (hm : ∀ t, ∫ ω,X t ω ∂μ = m)
    {η a β : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (hβ : 0 < β) (hP : a+η ≤ m) (N : ℕ) :
    (∫⁻ ω, ((min (oneStreamTime η a β (fun t => X t ω)) (N : ℕ∞) : ℕ∞) : ENNReal) ∂μ) ≤
      ENNReal.ofReal (2*(β+η)/η^2) := by
  let q (ω : Ω) : ℝ := (cappedTime η a β (fun t => X t ω) N : ℝ)
  let f (t : ℕ) (ω : Ω) := flag η a β (fun k => X k ω) t
  let G (ω : Ω) := oneStreamStat η a (fun k => X k ω) (cappedTime η a β (fun t => X t ω) N)
  let D := inc η a m
  have Q (ω : Ω) : q ω = ∑ t ∈ Finset.range N, f t ω := by
    have H := flag_sum η a β (fun t => X t ω) N (fun _ => 1)
    simpa [q,f] using H.symm
  have E (ω : Ω) : G ω = ∑ t ∈ Finset.range N, f t ω * inc η a (X t ω) := by
    unfold G f
    rw [flag_sum,stat_sum]
  have Qi : Integrable q μ := by
    rw [show q = _ from funext Q]
    exact integrable_finset_sum _ (fun t _ => flag_integrable μ hX η a β t)
  have Gi : Integrable G μ := by
    rw [show G = _ from funext E]
    exact integrable_finset_sum _ (fun t _ => flag_increment_integrable μ hX hunit η a β t)
  have stepI (t : ℕ) : (∫ ω, inc η a (X t ω) ∂μ) = D := by
    have H := integrable_bounded_stream μ (hX t) (hunit t)
    have Hs : Integrable (fun ω => X t ω - a) μ := H.sub (integrable_const a)
    have Hi : Integrable (fun ω => η * (X t ω - a)) μ := Hs.const_mul η
    have Hc : Integrable (fun _ : Ω => η ^ 2 / 2) μ := integrable_const _
    unfold D inc
    rw [integral_sub Hi Hc,integral_const_mul,integral_sub H (integrable_const a),hm]
    simp
  have GI : (∫ ω,G ω ∂μ) = (∫ ω,q ω ∂μ)*D := by
    simp_rw [E,Q]
    rw [integral_finset_sum _ (fun t _ => flag_increment_integrable μ hX hunit η a β t),
      integral_finset_sum _ (fun t _ => flag_integrable μ hX η a β t),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    have H := (flag_indep hX hind η a β t).integral_fun_mul_eq_mul_integral
      (flag_measurable hX η a β t).aestronglyMeasurable
      (by have M : Measurable (fun ω => inc η a (X t ω)) := by unfold inc; fun_prop
          exact M.aestronglyMeasurable)
    change (∫ ω, f t ω * inc η a (X t ω) ∂μ) = _ at H
    rw [stepI] at H
    exact H
  have Gbd : (∫ ω,G ω ∂μ) ≤ β+η := by
    have H : ∀ᵐ ω ∂μ, ∀ t, X t ω ∈ Icc (-1:ℝ) 1 := ae_all_iff.mpr hunit
    have H' : ∀ᵐ ω ∂μ, G ω ≤ β+η := by
      filter_upwards [H] with ω ho
      exact capped_stat_upper η a β ha hη hβ _ (fun t => (ho t).2) N
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae Gi (integrable_const (β+η)) H'
  have Qp : 0 ≤ ∫ ω,q ω ∂μ := integral_nonneg (fun _ => Nat.cast_nonneg _)
  have Dbd : η^2/2 ≤ D := by
    have H := mul_nonneg hη.le (show 0 ≤ m-a-η by linarith)
    unfold D inc
    nlinarith only [H]
  have H := (mul_le_mul_of_nonneg_left Dbd Qp).trans (GI ▸ Gbd)
  have R : (∫ ω,q ω ∂μ) ≤ 2*(β+η)/η^2 := by
    apply (le_div_iff₀ (pow_pos hη 2)).2
    linarith
  have cast (ω : Ω) :
      ((min (oneStreamTime η a β (fun t => X t ω)) (N : ℕ∞) : ℕ∞) : ENNReal) = ENNReal.ofReal (q ω) := by
    rw [← cap_cast η a β _ N, ENat.toENNReal_coe]
    simp [q]
  simp_rw [cast,← ofReal_integral_eq_lintegral_ofReal Qi (ae_of_all _ fun _ => Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal R

end MetricMinTest.OneStream
end

section

open MeasureTheory ProbabilityTheory MetricMinTest MetricMinTest.OneStream
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μP : Measure Ω) [IsProbabilityMeasure μP]
    (X : ℕ → Ω → ℝ) (hXm : ∀ t, Measurable (X t)) (hind : iIndepFun X μP)
    (hX : ∀ t, ∀ᵐ ω ∂μP, X t ω ∈ Set.Icc (-1 : ℝ) 1) (mu : ℝ) (hmean : ∀ t, ∫ ω, X t ω ∂μP = mu)
    (a η β : ℝ) (ha : 0 ≤ a) (hη : 0 < η) (hβ : 0 < β) :
    (mu ≤ a → ∀ N : ℕ,
      μP {ω | oneStreamTime η a β (fun t => X t ω) ≤ N} ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (a + η ≤ mu → ∀ (N : ℕ) (ε : ℝ), 0 < ε → max (4 * β) (32 * Real.log (1 / ε)) ≤ N * η ^ 2 →
      μP {ω | (N : ℕ∞) < oneStreamTime η a β (fun t => X t ω)} ≤ ENNReal.ofReal ε) ∧
    (a + η ≤ mu → ∀ N : ℕ,
      ∫⁻ ω, ((min (oneStreamTime η a β (fun t => X t ω)) (N : ℕ∞) : ℕ∞) : ENNReal) ∂μP ≤
        ENNReal.ofReal (2 * (β + η) / η ^ 2)) ∧
    (mu ≤ a → ∀ N : ℕ,
      μP {ω | β ≤ oneStreamStat η a (fun t => X t ω) N} ≤ ENNReal.ofReal (Real.exp (-β))) ∧
    (a + η ≤ mu → ∀ (N : ℕ) (ε : ℝ), 0 < ε → max (4 * β) (32 * Real.log (1 / ε)) ≤ N * η ^ 2 →
      μP {ω | oneStreamStat η a (fun t => X t ω) N < β} ≤ ENNReal.ofReal ε) := by
  let S (ω : Ω) (n : ℕ) := oneStreamStat η a (fun t => X t ω) n
  have H (N : ℕ) (h : mu ≤ a) : μP {ω | ∃ t ≤ N, β ≤ S ω t} ≤
      ENNReal.ofReal (Real.exp (-β)) := null_pass μP X hXm hind hX hmean hη.le h β N
  refine ⟨?_,?_,fun h N => stopped_cost μP X hXm hind hX hmean ha hη hβ h N,?_,?_⟩
  · intro hm N
    refine (measure_mono ?_).trans (H N hm)
    intro ω hω
    obtain ⟨k,hk,h1,h2⟩ := (time_le_iff η a β (fun t => X t ω) N).mp hω
    exact ⟨k,hk,h2⟩
  · intro hm N ε hε hN
    refine (measure_mono ?_).trans (pos_fail μP X hXm hind hX hmean hη.le hm N hε hN)
    intro ω hω
    cases N with
    | zero => simpa [oneStreamStat] using hβ
    | succ k =>
      change oneStreamStat η a (fun t => X t ω) (k+1) < β
      change ((k+1 : ℕ) : ℕ∞) < oneStreamTime η a β (fun t => X t ω) at hω
      apply lt_of_not_ge
      intro h
      exact (not_le_of_gt hω) ((time_le_iff η a β (fun t => X t ω) (k+1)).mpr
        ⟨k+1,le_rfl,by omega,h⟩)
  · intro hm N
    refine (measure_mono ?_).trans (H N hm)
    intro ω hω
    exact ⟨N,le_rfl,hω⟩
  · intro hm N ε hε hN
    exact pos_fail μP X hXm hind hX hmean hη.le hm N hε hN
end
