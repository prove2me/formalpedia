-- Prove2me | solution 1 for SqueezeSense.theorem_58
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:18:09.857615+00:00
-- url     : https://prove2.me/submissions/66a7e7ff-73db-49fc-a61a-1430a8bf49e8

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

-- Rates
section
open MeasureTheory ProbabilityTheory Filter
namespace SqueezeSense

private lemma tableV_sumReal {T : ℕ} (p : PMF (Fin T → Bool)) :
    ∑ x, (p x).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), h,
    ENNReal.toReal_one]

lemma tableV_l1_bounds {T : ℕ} {p q : PMF (Fin T → Bool)} (hne : p ≠ q) :
    0 < l1Dist p q ∧ l1Dist p q ≤ 2 := by
  unfold l1Dist
  constructor
  · obtain ⟨x,hx⟩ := not_forall.mp (mt PMF.ext hne)
    exact Finset.sum_pos' (fun _ _ => abs_nonneg _)
      ⟨x, Finset.mem_univ _, abs_pos.mpr (sub_ne_zero.mpr
        (mt (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top x) (q.apply_ne_top x)).mp hx))⟩
  · calc
      _ ≤ ∑ x, ((p x).toReal + (q x).toReal) := by
        refine Finset.sum_le_sum fun x _ => abs_le.mpr ?_
        constructor <;> linarith [ENNReal.toReal_nonneg (a := p x),
          ENNReal.toReal_nonneg (a := q x)]
      _ = 2 := by rw [Finset.sum_add_distrib, tableV_sumReal, tableV_sumReal]; norm_num

lemma tableV_D_bounds {T : ℕ} {z : ℝ} (hz : 1 ≤ z) {p q : PMF (Fin T → Bool)}
    (hne : p ≠ q) : 0 < DTableV z p q ∧ DTableV z p q ≤ 4 := by
  obtain ⟨hpos,hmax⟩ := tableV_l1_bounds hne
  have hb : 0 < 1 - Real.exp (-z ^ 2 / 4) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    nlinarith
  unfold DTableV
  constructor
  · positivity
  · exact (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ hb.le (sub_le_self _ (Real.exp_pos _).le))).trans (by nlinarith)

-- When D is large, use a separate ceiling bound: adding one to 9/D would lose the factor 12.
private lemma tableV_round {D : ℝ} (hd : 0 < D) (hmax : D ≤ 4) :
    (⌈9 / D⌉₊ : ℝ) ≤ 12 / D := by
  rcases le_total D 3 with h | h
  · refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 9 / D)).le.trans ?_
    field_simp
    linarith
  · have hc : ⌈9 / D⌉₊ ≤ 3 := by
      rw [Nat.ceil_le, div_le_iff₀ hd]
      norm_num
      linarith
    refine le_trans (b := (3 : ℝ)) (by exact_mod_cast hc) ?_
    rw [le_div_iff₀ hd]
    linarith

theorem tableV_time (T : ℕ) (_hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (p q : PMF (Fin T → Bool)) (hne : p ≠ q) :
    ((nTableV z p q * T : ℕ) : ℝ) ≤
      12 * T / ((1 - Real.exp (-z ^ 2 / 4)) ^ (2 * T) * l1Dist p q ^ 2) := by
  obtain ⟨hD,hmax⟩ := tableV_D_bounds hz hne
  rw [Nat.cast_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (tableV_round hD hmax) (Nat.cast_nonneg _)

-- Eventually the single-bit error scale is at most T⁻². Bernoulli's inequality then
-- bounds the attenuation of the whole block away from zero by an absolute constant.
private lemma tableV_attenuation (T : ℕ) (hT : 4 ≤ T) (z : ℝ)
    (hz : 4 ≤ z / Real.sqrt (Real.log T)) :
    1 / 2 ≤ (1 - Real.exp (-z ^ 2 / 4)) ^ (2 * T) := by
  have ht : 4 ≤ (T : ℝ) := by exact_mod_cast hT
  have ht0 : 0 < (T : ℝ) := by linarith
  have hl := Real.log_pos (show 1 < (T : ℝ) by linarith)
  have hz' := (le_div_iff₀ (Real.sqrt_pos.2 hl)).mp hz
  have he : Real.exp (-z ^ 2 / 4) ≤ 1 / (T : ℝ) ^ 2 := by
    calc
      _ ≤ Real.exp (-((2 : ℕ) * Real.log T)) := by
        apply Real.exp_le_exp.mpr
        norm_num
        have hs := pow_le_pow_left₀ (show 0 ≤ 4 * Real.sqrt (Real.log T) by positivity) hz' 2
        nlinarith [Real.sq_sqrt hl.le]
      _ = _ := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log ht0, one_div]
  have he' := (le_div_iff₀ (by positivity : 0 < (T : ℝ) ^ 2)).mp he
  have ht2 : (4 : ℝ) * T * Real.exp (-z ^ 2 / 4) ≤ 1 := by
    apply le_of_mul_le_mul_right _ ht0
    nlinarith
  have hsmall : Real.exp (-z ^ 2 / 4) ≤ 2 := by
    nlinarith [Real.exp_pos (-z ^ 2 / 4)]
  rw [sub_eq_add_neg]
  refine le_trans ?_ (one_add_mul_le_pow (neg_le_neg hsmall) (2 * T))
  push_cast
  linarith

theorem tableV_poly (zf : ℕ → ℝ) (hz : ∀ T, 1 ≤ zf T)
    (hlim : Filter.Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T))
      Filter.atTop Filter.atTop)
    (p q : (T : ℕ) → PMF (Fin T → Bool)) (hne : ∀ T : ℕ, 1 ≤ T → p T ≠ q T)
    (hlower : ∃ K a : ℝ, 0 < K ∧ ∀ T : ℕ, 1 ≤ T → 1 / (K * (T : ℝ) ^ a) ≤ l1Dist (p T) (q T)) :
    ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T →
      ((nTableV (zf T) (p T) (q T) * T : ℕ) : ℝ) ≤ C * (T : ℝ) ^ k := by
  obtain ⟨K,a,hK,ha⟩ := hlower
  obtain ⟨m,hm⟩ := exists_nat_gt a
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_ge_atTop 4))
  let S : ℕ → ℝ := fun T => ((nTableV (zf T) (p T) (q T) * T : ℕ) : ℝ)
  let B : ℝ := ∑ t ∈ Finset.range (max N 4), S t
  refine ⟨2 * m + 1, max (24 * K ^ 2) B, fun T hT => ?_⟩
  have ht : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have ht0 : 0 < (T : ℝ) := by linarith
  rcases lt_or_ge T (max N 4) with hsmall | hlarge
  · have hs : ∀ t, 0 ≤ S t := fun _ => Nat.cast_nonneg _
    have hB : S T ≤ B := Finset.single_le_sum (fun i _ => hs i) (Finset.mem_range.mpr hsmall)
    exact (hB.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (le_trans (by positivity) (le_max_left _ _)) (one_le_pow₀ ht))
  obtain ⟨hTN,hT4⟩ := max_le_iff.mp hlarge
  have hA := tableV_attenuation T hT4 (zf T) (hN T hTN)
  have hl1 : 1 / (K * (T : ℝ) ^ m) ≤ l1Dist (p T) (q T) := by
    apply le_trans _ (ha T hT)
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left ?_ hK.le)
    exact (Real.rpow_le_rpow_of_exponent_le ht hm.le).trans_eq (Real.rpow_natCast _ _)
  have hD : 1 / 2 * (1 / (K * (T : ℝ) ^ m)) ^ 2 ≤ DTableV (zf T) (p T) (q T) :=
    mul_le_mul hA (pow_le_pow_left₀ (by positivity) hl1 _) (sq_nonneg _)
      (le_trans (by norm_num) hA)
  calc
    _ ≤ 12 * T / DTableV (zf T) (p T) (q T) := tableV_time T hT _ (hz T) _ _ (hne T hT)
    _ ≤ 12 * T / (1 / 2 * (1 / (K * (T : ℝ) ^ m)) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hD
    _ = 24 * K ^ 2 * (T : ℝ) ^ (2 * m + 1) := by
      rw [pow_succ (T : ℝ) (2 * m), Nat.mul_comm 2 m, pow_mul]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end SqueezeSense
end

-- Readout
section
open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Integrating over a whole pulse recovers one coefficient. Only the open interval
is used, so the touching endpoints of adjacent pulse supports do not contribute. -/
theorem readout_pulse_integral {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (m : ℕ → ℝ) (i : ℕ) :
    (∫ t in (i : ℝ)..((i : ℝ) + 1), pulsedSig φ m t) = m i := by
  calc
    _ = ∫ t in (i : ℝ)..((i : ℝ) + 1), m i * φ (t - i) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro t ht
      obtain ⟨ht₁, ht₂⟩ := ht
      unfold pulsedSig
      refine tsum_eq_single i fun j hji => ?_
      refine mul_eq_zero_of_right _ (hφ.2.1 _ ?_)
      intro htj
      obtain ⟨htj₁, htj₂⟩ := htj
      rcases hji.lt_or_gt with h | h
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        linarith
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith
    _ = m i := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
        sub_self, add_sub_cancel_left, hφ.2.2.2, mul_one]

theorem measurable_half_readout (c₀ c₁ c : ℝ) :
    Measurable (BitTest.eval (.half c₀ c₁ c)) := by
  apply measurable_to_bool
  simp only [Set.preimage, Set.mem_singleton_iff, BitTest.eval, decide_eq_true_eq]
  have hm (i : Fin 2) : Measurable fun y : E2 => y i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).measurable
  exact measurableSet_lt measurable_const
    ((measurable_const.mul (hm 0)).add (measurable_const.mul (hm 1)))

theorem unitReadout_outcome {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (z : ℝ) (m : ℕ → ℝ) (i : ℕ) :
    (unitReadoutExp z).outcome i (pulsedSig φ m) =
      (gaussianReal (m i) (Real.toNNReal (1 / (2 * z ^ 2)))).map (fun x => vec2 x 0) := by
  simp [unitReadoutExp, GaussExp.outcome, GaussExp.outMean, GaussExp.outCov,
    GaussExp.evolveAux, readout_pulse_integral hφ, covOf, rot,
    Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two, div_eq_mul_inv, mul_comm]

private theorem measurable_readoutVec : Measurable fun x : ℝ => vec2 x 0 := by
  apply Continuous.measurable
  unfold vec2
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun x : ℝ => ![x, (0 : ℝ)]) ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

variable {α : Type}

private theorem readout_next (test : BitTest) (ht : Measurable test.eval)
    (es : List GaussExp) (dec : List Bool → α) (f : ℝ → ℝ) (g : α → ENNReal) (t : ℝ) :
    Measurable fun y => (readoutTree test es (fun bs => dec (test.eval y :: bs))).acc f g t :=
  (measurable_of_countable (fun b : Bool =>
    (readoutTree test es (fun bs => dec (b :: bs))).acc f g t)).comp ht

theorem readoutTree_meas (test : BitTest) (ht : Measurable test.eval)
    (es : List GaussExp) (dec : List Bool → α) : (readoutTree test es dec).Meas := by
  induction es generalizing dec with
  | nil => rw [readoutTree]; exact .stop _
  | cons e es ih =>
    rw [readoutTree]
    exact .exp _ _ (fun _ => ih _) (fun f g t => readout_next test ht es dec f g t)

private theorem readoutTree_valid {z : ℝ} (hz : 1 ≤ z) (test : BitTest) (N : ℕ)
    (dec : List Bool → α) (t S : ℝ) (hS : t + N ≤ S) :
    (readoutTree test (List.replicate N (unitReadoutExp z)) dec).Valid z S t := by
  induction N generalizing dec t with
  | zero => simp [readoutTree, GTree.Valid]
  | succ N ih =>
    rw [List.replicate_succ, readoutTree, GTree.Valid]
    rw [Nat.cast_succ] at hS
    have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    refine ⟨?_, ?_, fun y => ih _ (t + 1) ?_⟩
    · simp [GaussExp.ValidSq, unitReadoutExp, hz]
    · change t + 1 ≤ S
      linarith
    · linarith

/-- The first measurement is a translated real Gaussian, embedded on the horizontal
axis. This recursion works with every measurable readout test and every decoder. -/
theorem readoutTree_step {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (z : ℝ) (test : BitTest)
    (ht : Measurable test.eval) (N : ℕ) (dec : List Bool → α) (g : α → ENNReal)
    (i : ℕ) (m : ℕ → ℝ) :
    (readoutTree test (List.replicate (N + 1) (unitReadoutExp z)) dec).acc (pulsedSig φ m) g i =
      ∫⁻ x, (readoutTree test (List.replicate N (unitReadoutExp z))
        (fun bs => dec (test.eval (vec2 x 0) :: bs))).acc (pulsedSig φ m) g (↑(i + 1 : ℕ))
          ∂gaussianReal (m i) (Real.toNNReal (1 / (2 * z ^ 2))) := by
  rw [List.replicate_succ, readoutTree, GTree.acc, unitReadout_outcome hφ,
    lintegral_map (readout_next test ht _ dec _ g _) measurable_readoutVec, Nat.cast_succ]
  rfl

theorem readoutTree_measurable_acc {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (z : ℝ)
    (test : BitTest) (ht : Measurable test.eval) (N : ℕ) (dec : List Bool → α)
    (g : α → ENNReal) (i : ℕ) :
    Measurable fun m =>
      (readoutTree test (List.replicate N (unitReadoutExp z)) dec).acc (pulsedSig φ m) g i := by
  induction N generalizing i dec with
  | zero => simp [readoutTree, GTree.acc, measurable_const]
  | succ N ih =>
    let es := List.replicate N (unitReadoutExp z)
    let k (b : Bool) (m : ℕ → ℝ) :=
      (readoutTree test es (fun bs => dec (b :: bs))).acc (pulsedSig φ m) g (↑(i+1 : ℕ))
    let v := Real.toNNReal (1 / (2 * z ^ 2))
    have eq (m : ℕ → ℝ) :
        (readoutTree test (List.replicate (N + 1) (unitReadoutExp z)) dec).acc (pulsedSig φ m) g i =
        ∫⁻ x, k (test.eval (vec2 (x + m i) 0)) m ∂gaussianReal 0 v := by
      rw [readoutTree_step hφ z test ht N dec g i m]
      have shift : gaussianReal (m i) v = (gaussianReal 0 v).map (fun x => x + m i) := by
        rw [gaussianReal_map_add_const, zero_add]
      rw [shift]
      exact lintegral_map (μ := gaussianReal 0 v) (g := fun x : ℝ => x + m i)
        ((readout_next test ht es dec (pulsedSig φ m) g
          (↑(i+1 : ℕ))).comp measurable_readoutVec) (by fun_prop)
    simp_rw [eq]
    apply Measurable.lintegral_prod_right
    let B (w : (ℕ → ℝ) × ℝ) := test.eval (vec2 (w.2 + w.1 i) 0)
    have hB : Measurable B :=
      ht.comp (measurable_readoutVec.comp
        (measurable_snd.add ((measurable_pi_apply i).comp measurable_fst)))
    have hk (b : Bool) : Measurable (k b) := ih (fun bs => dec (b :: bs)) (i+1)
    have hif : Measurable fun w : (ℕ → ℝ) × ℝ =>
        if B w = true then k true w.1 else k false w.1 :=
      Measurable.ite (hB (measurableSet_singleton true)) ((hk true).comp measurable_fst)
        ((hk false).comp measurable_fst)
    change Measurable (fun w : (ℕ → ℝ) × ℝ => k (B w) w.1)
    convert hif using 1
    funext w
    cases B w <;> simp

theorem unitReadout_protocol {φ : ℝ → ℝ} (hφ : IsPulseShape φ) {z : ℝ}
    (hz : 1 ≤ z) (test : BitTest) (ht : Measurable test.eval) (N : ℕ)
    (dec : List Bool → α) :
    IsGaussProtocol z N (pulsedSig φ)
      (readoutTree test (List.replicate N (unitReadoutExp z)) dec) :=
  ⟨readoutTree_valid hz test N dec 0 _ (by simp), readoutTree_meas test ht _ dec,
    fun g => by simpa using readoutTree_measurable_acc hφ z test ht N dec g 0⟩

private theorem readout_integral_bit (μ : Measure ℝ) (f : ℝ → Bool) (hf : Measurable f)
    (g : Bool → ENNReal) :
    (∫⁻ x, g (f x) ∂μ) = ∑ b : Bool, μ {x : ℝ | f x = b} * g b := by
  rw [← lintegral_map (measurable_of_countable g) hf, lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Measure.map_apply hf (measurableSet_singleton _), mul_comm]
  rfl

/-- Conditionally on the signal, any measurable threshold readout has the
independent finite-product law. No assumptions on the decoder are needed. -/
theorem readoutTree_acc_product {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (z : ℝ)
    (test : BitTest) (ht : Measurable test.eval) (L : ℕ)
    (dec : List Bool → α) (g : α → ENNReal) (m : ℕ → ℝ) (k : ℕ) :
    (readoutTree test (List.replicate L (unitReadoutExp z)) dec).acc (pulsedSig φ m) g k =
      ∑ x : Fin L → Bool,
        (∏ i : Fin L, gaussianReal (m (k + i)) (Real.toNNReal (1 / (2 * z ^ 2)))
          {u : ℝ | test.eval (vec2 u 0) = x i}) * g (dec (List.ofFn x)) := by
  induction L generalizing k dec with
  | zero => simp [readoutTree, GTree.acc]
  | succ L ih =>
    rw [readoutTree_step hφ z test ht L dec g k m]
    let f := fun u : ℝ => test.eval (vec2 u 0)
    let K := fun b : Bool => (readoutTree test (List.replicate L (unitReadoutExp z))
      (fun bs => dec (b :: bs))).acc (pulsedSig φ m) g (↑(k + 1 : ℕ))
    refine (readout_integral_bit _ f (ht.comp measurable_readoutVec) K).trans ?_
    rw [← (Fin.consEquiv (n := L) (fun _ => Bool)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold K f
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero,
      Nat.add_zero, Nat.add_right_comm k 1, Nat.add_assoc, mul_assoc]

theorem tableV_acc {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (z : ℝ) (L : ℕ)
    (dec : List Bool → α) (g : α → ENNReal) (m : ℕ → ℝ) :
    (readoutTree (.half (-1) 0 0) (List.replicate L (unitReadoutExp z)) dec).acc
      (pulsedSig φ m) g 0 =
      ∑ x : Fin L → Bool, (∏ i : Fin L, gaussianReal (m i) (Real.toNNReal (1 / (2 * z ^ 2)))
        {u : ℝ | decide (u < 0) = x i}) * g (dec (List.ofFn x)) := by
  simpa [BitTest.eval, vec2] using
    readoutTree_acc_product hφ z (.half (-1) 0 0) (measurable_half_readout _ _ _) L dec g m 0

theorem tableV_protocol (T : ℕ) (z : ℝ) (hz : 1 ≤ z) (p q : PMF (Fin T → Bool))
    (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    IsGaussProtocol z ((nTableV z p q * T : ℕ) : ℝ) (pulsedSig φ) (tableV z p q) :=
  unitReadout_protocol hφ hz _ (measurable_half_readout _ _ _) _ _

end SqueezeSense
end

-- Gaussian
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

private lemma v_pos_bit {z : ℝ} (hz : 1 ≤ z) :
    Real.toNNReal (1 / (2 * z ^ 2)) ≠ 0 := by
  have : 0 < z := by linarith
  exact (Real.toNNReal_pos.mpr (by positivity)).ne'

private theorem left_bit_err (b : ℝ) (v : NNReal) :
    gaussianReal b v (Set.Iio 0) = gaussianReal 0 v (Set.Ioi b) := by
  have h := gaussianReal_map_const_sub (μ := 0) (v := v) b
  rw [sub_zero] at h
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Iio]
  congr 1
  ext x
  simp

private theorem right_bit_err (b : ℝ) (v : NNReal) :
    gaussianReal (-b) v (Set.Ioi 0) = gaussianReal 0 v (Set.Ioi b) := by
  have h := gaussianReal_map_sub_const (μ := 0) (v := v) b
  rw [zero_sub] at h
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x
  simp

private theorem bit_right_compl (b : ℝ) {v : NNReal} (hv : v ≠ 0) :
    (gaussianReal b v (Set.Ioi 0)).toReal = 1 - (gaussianReal b v (Set.Iio 0)).toReal := by
  let : NullSingletonClass (gaussianReal b v) := nullSingletonClass_gaussianReal hv
  rw [measure_congr Ioi_ae_eq_Ici, ← Set.compl_Iio]
  exact probReal_compl_eq_one_sub measurableSet_Iio

private theorem bit_gauss_half {v : NNReal} (hv : v ≠ 0) :
    (gaussianReal 0 v (Set.Ioi 0)).toReal = 1 / 2 := by
  have h := bit_right_compl 0 hv
  rw [left_bit_err] at h
  linarith

private theorem bit_cond (b : ℝ) {v : NNReal} (hv : v ≠ 0) (x y : Bool) :
    (gaussianReal (sgn x * b) v {u : ℝ | decide (u < 0) = y}).toReal =
    if y = x then 1 - (gaussianReal 0 v (Set.Ioi b)).toReal
    else (gaussianReal 0 v (Set.Ioi b)).toReal := by
  have hc : {u : ℝ | decide (u < 0) = false} = (Set.Iio 0)ᶜ := by ext; simp
  have ht : {u : ℝ | decide (u < 0) = true} = Set.Iio 0 := by ext; simp
  have hn := bit_right_compl (-b) hv
  rw [right_bit_err] at hn
  have hh (a : ℝ) : (gaussianReal a v (Set.Iio 0)ᶜ).toReal =
      1 - (gaussianReal a v (Set.Iio 0)).toReal := probReal_compl_eq_one_sub measurableSet_Iio
  cases x <;> cases y <;>
    simp only [sgn, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, neg_mul, one_mul,
      hc, ht, hh, left_bit_err b] <;> linarith

private theorem tail_integrable_bit (v : NNReal) :
    Integrable (fun b : ℝ => (gaussianReal 0 v (Set.Ioi b)).toReal) (ampLaw : Measure ℝ) := by
  have h : Antitone (fun b : ℝ => (gaussianReal 0 v (Set.Ioi b)).toReal) :=
    fun _ _ hab => measureReal_mono (Set.Ioi_subset_Ioi hab)
  apply (integrable_const (1 : ℝ)).mono' h.measurable.aestronglyMeasurable
  exact ae_of_all _ fun b => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one

theorem tableV_bit (z : ℝ) (hz : 1 ≤ z) (x y : Bool) :
    (∫ b, (gaussianReal (sgn x * b) (Real.toNNReal (1 / (2 * z ^ 2)))
        {u : ℝ | decide (u < 0) = y}).toReal ∂(ampLaw : Measure ℝ)) =
      if y = x then 1 - epsJ3 z else epsJ3 z := by
  simp_rw [fun b => bit_cond b (v_pos_bit hz) x y]
  by_cases h : y = x
  · simp only [h, if_true, integral_sub (integrable_const _) (tail_integrable_bit _)]
    simp [epsJ3]
  · simp [h, epsJ3]

theorem epsJ3_nonneg (z : ℝ) : 0 ≤ epsJ3 z :=
  integral_nonneg (fun _ => ENNReal.toReal_nonneg)

theorem tableV_bit_meas (z : ℝ) (y : Bool) :
    Measurable fun m : ℝ => gaussianReal m (Real.toNNReal (1 / (2 * z ^ 2)))
      {u : ℝ | decide (u < 0) = y} := by
  have hs : MeasurableSet {u : ℝ | decide (u < 0) = y} := by
    cases y <;> simp <;> measurability
  exact (Measure.measurable_coe hs).comp
    (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))

theorem tableV_bit_enn (z : ℝ) (hz : 1 ≤ z) (x y : Bool) :
    (∫⁻ b, gaussianReal (sgn x * b) (Real.toNNReal (1 / (2 * z ^ 2)))
        {u : ℝ | decide (u < 0) = y} ∂(ampLaw : Measure ℝ)) =
      ENNReal.ofReal (if y = x then 1 - epsJ3 z else epsJ3 z) := by
  have hm : Measurable (fun b : ℝ => gaussianReal (sgn x * b) (Real.toNNReal (1 / (2 * z ^ 2)))
      {u : ℝ | decide (u < 0) = y}) := (tableV_bit_meas z y).comp (by fun_prop)
  have hi : Integrable (fun b : ℝ => (gaussianReal (sgn x * b) (Real.toNNReal (1 / (2 * z ^ 2)))
      {u : ℝ | decide (u < 0) = y}).toReal) (ampLaw : Measure ℝ) := by
    apply (integrable_const (1 : ℝ)).mono' hm.ennreal_toReal.aestronglyMeasurable
    exact ae_of_all _ fun b => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact measureReal_le_one
  rw [← tableV_bit z hz x y, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ =>
    ENNReal.toReal_nonneg)]
  exact lintegral_congr fun _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

private theorem bit_tail_integral (b : ℝ) {v : NNReal} (hv : v ≠ 0) :
    (gaussianReal b v (Set.Ioi 0)).toReal = ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal b v x := by
  rw [gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Ioi (fun x _ => gaussianPDFReal_nonneg _ _ _)

theorem bit_gaussian_tail (z : ℝ) (hz : 1 ≤ z) (b : ℝ) (hb : 1 / 2 ≤ b) :
    (gaussianReal 0 (Real.toNNReal (1 / (2 * z ^ 2))) (Set.Ioi b)).toReal ≤
      Real.exp (-z ^ 2 / 4) * (1 / 2) := by
  let v := Real.toNNReal (1 / (2 * z ^ 2))
  have hv := v_pos_bit hz
  have hz' : 0 < z := by linarith
  have he (a : ℝ) : -a ^ 2 / (2 * (v : ℝ)) = -a ^ 2 * z ^ 2 := by
    dsimp only [v]
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
  rw [← right_bit_err, ← bit_gauss_half hv, bit_tail_integral _ hv, bit_tail_integral _ hv,
    ← integral_const_mul]
  refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn measurableSet_Ioi ?_
  intro x hx
  have hx' : 0 < x := hx
  have hd : x ^ 2 + 1 / 4 ≤ (x - -b) ^ 2 := by
    nlinarith [mul_nonneg hx'.le (show 0 ≤ b by linarith), sq_nonneg (b - 1/2)]
  rw [gaussianPDFReal, gaussianPDFReal, sub_zero, mul_left_comm (Real.exp _),
    ← Real.exp_add, he, he]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg z)]))
    (by positivity)

theorem two_mul_epsJ3_le (z : ℝ) (hz : 1 ≤ z) : 2 * epsJ3 z ≤ Real.exp (-z ^ 2 / 4) := by
  have ha : ∀ᵐ b ∂(ampLaw : Measure ℝ), b ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) :=
    ae_restrict_mem measurableSet_Icc
  have h : epsJ3 z ≤ ∫ _b : ℝ, Real.exp (-z ^ 2 / 4) * (1 / 2) ∂(ampLaw : Measure ℝ) :=
    integral_mono_ae (tail_integrable_bit _) (integrable_const _)
      (ha.mono fun b hb => bit_gaussian_tail z hz b hb.1)
  rw [integral_const, probReal_univ, one_smul] at h
  linarith

end SqueezeSense
end

-- OneBlock
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

theorem tableV_prod_lintegral {ι E : Type} [Fintype ι] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (f : ι → E → ENNReal) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : ι → E, ∏ i, f i (x i) ∂Measure.pi (fun _ => μ)) = ∏ i, ∫⁻ t, f i t ∂μ := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i (x : ι → E) => f i (x i))
    (iIndepFun_pi (X := f) fun i => (hf i).aemeasurable)
    (fun i => (hf i).comp (measurable_pi_apply _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← lintegral_map (hf i) (measurable_pi_apply i), (measurePreserving_eval (fun _ => μ) i).map_eq]

theorem tableV_one_block {T : ℕ} (z : ℝ) (hz : 1 ≤ z) (p : PMF (Fin T → Bool)) (y : Fin T → Bool) :
    (∫⁻ b, ∏ i, gaussianReal (b i) (Real.toNNReal (1 / (2 * z ^ 2)))
       {u : ℝ | decide (u < 0) = y i} ∂(htLaw p : Measure (Fin T → ℝ))) =
    ENNReal.ofReal (noisyBlockLaw (epsJ3 z) p y) := by
  let f (i : Fin T) (a : ℝ) :=
    gaussianReal a (Real.toNNReal (1 / (2 * z ^ 2))) {u : ℝ | decide (u < 0) = y i}
  have hm : Measurable fun b : Fin T → ℝ => ∏ i, f i (b i) :=
    Finset.measurable_prod _ fun i _ => (tableV_bit_meas z (y i)).comp (measurable_pi_apply i)
  have hn (x : Fin T → Bool) (i : Fin T) :
      0 ≤ if y i = x i then 1 - epsJ3 z else epsJ3 z := by
    split
    · have h := two_mul_epsJ3_le z hz
      have h' : Real.exp (-z ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    · exact epsJ3_nonneg z
  change (∫⁻ b, ∏ i, f i (b i) ∂(p.toMeasure.prod (Measure.pi fun _ : Fin T =>
    (ampLaw : Measure ℝ))).map signedAmp) = _
  rw [lintegral_map hm measurable_signedAmp]
  change (∫⁻ xb, ∏ i, f i (signedAmp xb i) ∂p.toMeasure.prod (Measure.pi fun _ : Fin T =>
    (ampLaw : Measure ℝ))) = _
  rw [lintegral_prod (fun xb => ∏ i, f i (signedAmp xb i)) (hm.comp measurable_signedAmp).aemeasurable, lintegral_fintype, noisyBlockLaw,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.prod_nonneg fun i _ => hn x i))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [p.toMeasure_apply_singleton _ (measurableSet_singleton _),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (p.apply_ne_top x),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hn x i), mul_comm]
  congr 1
  change (∫⁻ b : Fin T → ℝ, ∏ i, f i (sgn (x i) * b i) ∂Measure.pi fun _ =>
    (ampLaw : Measure ℝ)) = _
  rw [tableV_prod_lintegral (ampLaw : Measure ℝ) (fun i b => f i (sgn (x i) * b))
    (fun i => (tableV_bit_meas z (y i)).comp (by fun_prop))]
  exact Finset.prod_congr rfl fun i _ => tableV_bit_enn z hz (x i) (y i)

end SqueezeSense
end

-- Relabel
section
namespace SqueezeSense

/-- Regroup consecutive bits in the order used by the signal and the decoder. -/
def blocksEquiv (n T : ℕ) : (Fin (n*T) → Bool) ≃ (Fin n → Fin T → Bool) :=
  ((finProdFinEquiv (m := n) (n := T)).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.curry (Fin n) (Fin T) Bool)

theorem blocksEquiv_apply {n T : ℕ} (x : Fin (n*T) → Bool) (j : Fin n) (i : Fin T) :
    blocksEquiv n T x j i = x (finProdFinEquiv (j,i)) := rfl

theorem blockBits_ofFn {n T : ℕ} (x : Fin (n*T) → Bool) (j : Fin n) :
    blockBits T (List.ofFn x) j = blocksEquiv n T x j := by
  funext i
  have e : (j : ℕ) * T + i = (finProdFinEquiv (j, i) : ℕ) := by
    rw [finProdFinEquiv_apply_val, add_comm, mul_comm]
  rw [blocksEquiv_apply, blockBits, e, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dif_pos (finProdFinEquiv (j, i)).isLt]
  rfl

theorem blocksToSeq_fin {n T : ℕ} (hT : 1 ≤ T) (B : ℕ → Fin T → ℝ) (j : Fin n) (i : Fin T) :
    blocksToSeq T B (finProdFinEquiv (j,i)) = B j i := by
  rw [blocksToSeq, dif_pos (show 0 < T from hT), finProdFinEquiv_apply_val]
  simp [Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

end SqueezeSense
end

-- Truncate
section
open MeasureTheory ProbabilityTheory

namespace SqueezeSense

lemma measurable_blocksToSeq (T : ℕ) : Measurable (blocksToSeq T) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold blocksToSeq
  split
  · exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  · exact measurable_const

lemma measurable_prefixBlocks {T N : ℕ} :
    Measurable fun b : Fin N → Fin T → ℝ =>
      blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0) := by
  apply (measurable_blocksToSeq T).comp
  apply measurable_pi_lambda
  intro j
  split
  · exact measurable_pi_apply _
  · exact measurable_const

/-- The law of a function of the first N blocks is unchanged on replacing the
infinite stream of independent blocks with a finite product and padding by zero. -/
theorem blockSignal_prefix {T N : ℕ} (hT : 1 ≤ T) (q : ProbabilityMeasure (Fin T → ℝ))
    (g : (ℕ → ℝ) → ENNReal) (hg : Measurable g)
    (localg : ∀ m m' : ℕ → ℝ, (∀ i, i < N * T → m i = m' i) → g m = g m') :
    (∫⁻ m, g m ∂blockSignal T q) =
      ∫⁻ b : Fin N → Fin T → ℝ, g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0))
        ∂Measure.pi (fun _ => (q : Measure (Fin T → ℝ))) := by
  have hproj : (Measure.infinitePi (fun _ : ℕ => (q : Measure (Fin T → ℝ)))).map
      (fun B (j : Fin N) => B j.val) = Measure.pi (fun _ : Fin N => (q : Measure (Fin T → ℝ))) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj (f := Fin.val) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have hprefix : Measurable fun b : Fin N → Fin T → ℝ =>
      g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0)) :=
    hg.comp measurable_prefixBlocks
  rw [blockSignal, lintegral_map hg (measurable_blocksToSeq T), ← hproj,
    lintegral_map hprefix
      (show Measurable (fun B : ℕ → Fin T → ℝ => fun j : Fin N => B j.val) by fun_prop)]
  refine lintegral_congr fun B => localg _ _ (fun i hi => ?_)
  have hj : i / T < N := (Nat.div_lt_iff_lt_mul hT).mpr hi
  simp [blocksToSeq, show 0 < T from hT, hj]

theorem htSignal_eq {T N : ℕ} (hT : 1 ≤ T) (p : PMF (Fin T → Bool))
    (g : (ℕ → ℝ) → ENNReal) (hg : Measurable g)
    (localg : ∀ m m' : ℕ → ℝ, (∀ i, i < N*T → m i = m' i) → g m = g m') :
    (∫⁻ m, g m ∂blockSignal T (htLaw p)) =
      ∫⁻ b : Fin N → Fin T → ℝ, g (blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0))
        ∂Measure.pi (fun _ => (htLaw p : Measure (Fin T → ℝ))) :=
  blockSignal_prefix hT (htLaw p) g hg localg

end SqueezeSense
end

-- Stream
section
open MeasureTheory ProbabilityTheory
namespace SqueezeSense

/- A finite word is first split into blocks, then averaged over the
independent block signals. This identity also applies when n = 0. -/
theorem stream_word_law {T n : ℕ} (hT : 1 ≤ T)
    (law : ProbabilityMeasure (Fin T → ℝ))
    (K : Bool → ℝ → ENNReal) (hK : ∀ a, Measurable (K a))
    (P : (Fin T → Bool) → ℝ)
    (hblock : ∀ y : Fin T → Bool,
      (∫⁻ b, ∏ i, K (y i) (b i) ∂(law : Measure (Fin T → ℝ))) = ENNReal.ofReal (P y))
    (x : Fin (n*T) → Bool) :
    (∫⁻ m, ∏ i : Fin (n*T), K (x i) (m i) ∂blockSignal T law) =
      ∏ j : Fin n, ENNReal.ofReal (P (blocksEquiv n T x j)) := by
  let g (m : ℕ → ℝ) := ∏ i : Fin (n*T), K (x i) (m i)
  have hg : Measurable g :=
    Finset.measurable_prod _ fun i _ => (hK _).comp (measurable_pi_apply _)
  have hl : ∀ m m' : ℕ → ℝ, (∀ i, i < n*T → m i = m' i) → g m = g m' := by
    intro m m' h
    exact Finset.prod_congr rfl fun i _ => congrArg (K (x i)) (h i i.isLt)
  rw [blockSignal_prefix hT law g hg hl]
  let f (j : Fin n) (b : Fin T → ℝ) := ∏ i, K (blocksEquiv n T x j i) (b i)
  have hf (j) : Measurable (f j) :=
    Finset.measurable_prod _ fun i _ => (hK _).comp (measurable_pi_apply _)
  calc
    _ = ∫⁻ b : Fin n → Fin T → ℝ, ∏ j, f j (b j)
        ∂Measure.pi (fun _ => (law : Measure (Fin T → ℝ))) := by
      apply lintegral_congr
      intro b
      unfold g
      rw [← (finProdFinEquiv (m := n) (n := T)).prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
      rw [blocksToSeq_fin hT, dif_pos j.isLt]
      rfl
    _ = _ := by
      rw [tableV_prod_lintegral _ f hf]
      exact Finset.prod_congr rfl fun j _ => hblock _

theorem readout_success {T n : ℕ} (hT : 1 ≤ T)
    (law : ProbabilityMeasure (Fin T → ℝ))
    (K : Bool → ℝ → ENNReal) (hK : ∀ a, Measurable (K a))
    (P : (Fin T → Bool) → ℝ) (hP : ∀ y, 0 ≤ P y)
    (hblock : ∀ y : Fin T → Bool,
      (∫⁻ b, ∏ i, K (y i) (b i) ∂(law : Measure (Fin T → ℝ))) = ENNReal.ofReal (P y))
    {α : Type} [DecidableEq α] (dec : List Bool → α)
    (G : GTree α) (φ : ℝ → ℝ)
    (hacc : ∀ (g : α → ENNReal) (m : ℕ → ℝ),
      G.acc (pulsedSig φ m) g 0 = ∑ x : Fin (n*T) → Bool,
        (∏ i : Fin (n*T), K (x i) (m i)) * g (dec (List.ofFn x)))
    (a : α) :
    success G (pulsedSig φ) (blockSignal T law) {a} =
      ENNReal.ofReal (∑ y : Fin n → Fin T → Bool,
        if dec (List.ofFn ((blocksEquiv n T).symm y)) = a then ∏ j, P (y j) else 0) := by
  have hm (x : Fin (n*T) → Bool) :
      Measurable (fun m : ℕ → ℝ => ∏ i : Fin (n*T), K (x i) (m i)) :=
    Finset.measurable_prod _ fun i _ => (hK _).comp (measurable_pi_apply _)
  unfold success
  simp_rw [hacc]
  rw [lintegral_finsetSum (f := fun x : Fin (n*T) → Bool => fun m : ℕ → ℝ =>
      (∏ i : Fin (n*T), K (x i) (m i)) * Set.indicator {a} (1 : α → ENNReal) (dec (List.ofFn x)))
      _ (fun x _ => (hm x).mul measurable_const),
    ENNReal.ofReal_sum_of_nonneg (by
      intro y _
      split
      · exact Finset.prod_nonneg fun j _ => hP _
      · exact le_rfl), ← (blocksEquiv n T).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [lintegral_mul_const _ (hm x), stream_word_law hT law K hK P hblock x,
    Equiv.symm_apply_apply]
  by_cases he : dec (List.ofFn x) = a
  · rw [if_pos he, ENNReal.ofReal_prod_of_nonneg (fun i _ => hP _)]
    simp [he]
  · simp [he]

lemma success_of_real {v : ENNReal} {p : ℝ} (h : v = ENNReal.ofReal p)
    (hp : (2/3 : ℝ) ≤ p) : 2/3 ≤ v := by
  rw [h]
  simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 3)] using ENNReal.ofReal_le_ofReal hp
end SqueezeSense
end

-- Noisy
section
namespace SqueezeSense

variable {T : ℕ}

/- One bit of the binary symmetric channel, and its unnormalized inverse.
   Keeping the inverse unnormalized also covers ε = 1/2. -/
private def bscForward (ε : ℝ) (x y : Bool) : ℝ :=
  if y = x then 1 - ε else ε

private def bscBack (ε : ℝ) (x y : Bool) : ℝ :=
  if x = y then 1 - ε else -ε

private theorem bscForward_sum (ε : ℝ) (x : Bool) :
    ∑ y, bscForward ε x y = 1 := by
  cases x <;> simp [bscForward]

private theorem bscBack_abs (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1) (x y : Bool) :
    |bscBack ε x y| = bscForward ε y x := by
  unfold bscBack bscForward
  split <;> simp [abs_of_nonneg hε, abs_of_nonneg (sub_nonneg.mpr hε')]

private theorem bsc_single (ε : ℝ) (x w : Bool) :
    ∑ y, bscForward ε w y * bscBack ε x y = if x = w then 1 - 2 * ε else 0 := by
  cases x <;> cases w <;> simp [bscForward, bscBack] <;> ring

private theorem bsc_mass (ε : ℝ) (x : Fin T → Bool) :
    ∑ y : Fin T → Bool, ∏ i, bscForward ε (x i) (y i) = 1 := by
  rw [← Fintype.prod_sum (fun i y => bscForward ε (x i) y)]
  simp only [bscForward_sum, Finset.prod_const_one]

private theorem bsc_matrix_mul (ε : ℝ) (x w : Fin T → Bool) :
    ∑ y : Fin T → Bool, (∏ i, bscForward ε (w i) (y i)) * (∏ i, bscBack ε (x i) (y i)) =
      if x = w then (1 - 2 * ε) ^ T else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => bscForward ε (w i) y * bscBack ε (x i) y)]
  simp_rw [bsc_single]
  rw [Fintype.prod_ite_zero]
  simp [funext_iff]

/-- The signed inverse tensor power recovers the input scaled by the determinant per bit. -/
theorem noisyBlockLaw_inverse (ε : ℝ) (p : PMF (Fin T → Bool)) (x : Fin T → Bool) :
    (1 - 2 * ε) ^ T * (p x).toReal =
      ∑ y, noisyBlockLaw ε p y * (∏ i, if x i = y i then 1 - ε else -ε) := by
  change _ = ∑ y : Fin T → Bool,
    (∑ w, (p w).toReal * ∏ i, bscForward ε (w i) (y i)) * (∏ i, bscBack ε (x i) (y i))
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, bsc_matrix_mul]
  simp [mul_comm]

theorem noisyBlockLaw_nonneg (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (p : PMF (Fin T → Bool)) (y : Fin T → Bool) : 0 ≤ noisyBlockLaw ε p y := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.prod_nonneg fun i _ => ?_)
  split
  · exact sub_nonneg.mpr hε'
  · exact hε

theorem noisyBlockLaw_sum (ε : ℝ) (p : PMF (Fin T → Bool)) :
    ∑ y, noisyBlockLaw ε p y = 1 := by
  change (∑ y : Fin T → Bool, ∑ x, (p x).toReal * ∏ i, bscForward ε (x i) (y i)) = 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, bsc_mass, mul_one]
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), h, ENNReal.toReal_one]

/-- The absolute column sums of the unnormalized inverse equal one, giving the
    dimension-dependent lower bound on the distinguishability after readout. -/
theorem noisyBlockLaw_l1 (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (p q : PMF (Fin T → Bool)) :
    (1 - 2 * ε) ^ T * l1Dist p q ≤ ∑ y, |noisyBlockLaw ε p y - noisyBlockLaw ε q y| := by
  have hdet : 0 ≤ (1 - 2 * ε) ^ T := pow_nonneg (by linarith) _
  unfold l1Dist
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ x : Fin T → Bool, ∑ y, |noisyBlockLaw ε p y - noisyBlockLaw ε q y| *
          (∏ i, bscForward ε (y i) (x i)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← abs_of_nonneg hdet, ← abs_mul, mul_sub, noisyBlockLaw_inverse,
        noisyBlockLaw_inverse, ← Finset.sum_sub_distrib]
      simp_rw [← sub_mul]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      refine Finset.sum_le_sum fun y _ => le_of_eq ?_
      rw [abs_mul, Finset.abs_prod]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
        bscBack_abs ε hε (by linarith) (x i) (y i))
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, bsc_mass, mul_one]

end SqueezeSense
end

-- Testing
section
namespace SqueezeSense

section FiniteTesting

variable {X : Type} [Fintype X]

/-- Cauchy–Schwarz on the sum and difference of the two square roots. -/
private theorem testing_affinity (P Q : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hp1 : ∑ x, P x = 1) (hq1 : ∑ x, Q x = 1) :
    (∑ x, Real.sqrt (P x) * Real.sqrt (Q x)) ≤ 1 - (∑ x, |P x - Q x|) ^ 2 / 8 := by
  let A := fun x => Real.sqrt (P x)
  let B := fun x => Real.sqrt (Q x)
  have hA (x : X) : A x ^ 2 = P x := Real.sq_sqrt (hp x)
  have hB (x : X) : B x ^ 2 = Q x := Real.sq_sqrt (hq x)
  have hdiff (x : X) : |A x - B x| * (A x + B x) = |P x - Q x| := by
    have hn : 0 ≤ A x + B x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      _ = |(A x - B x) * (A x + B x)| := by rw [abs_mul, abs_of_nonneg hn]
      _ = _ := by
        rw [← hA, ← hB]
        congr 1
        ring
  have hminus (x : X) : |A x - B x| ^ 2 = P x + Q x - 2 * (A x * B x) := by
    rw [sq_abs, ← hA, ← hB]
    ring
  have hplus (x : X) : (A x + B x) ^ 2 = P x + Q x + 2 * (A x * B x) := by
    rw [← hA, ← hB]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => |A x - B x|) (fun x => A x + B x)
  simp only [hdiff, hminus, hplus, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp1, hq1,
    ← Finset.mul_sum] at h
  change (∑ x, A x * B x) ≤ _
  nlinarith only [h, sq_nonneg (1 - ∑ x, A x * B x)]

private theorem testing_tensor_sum (f : X → ℝ) (N : ℕ) :
    (∑ y : Fin N → X, ∏ i, f (y i)) = (∑ x, f x) ^ N := by
  simpa using (Fintype.prod_sum (κ := fun _ : Fin N => X) (fun _ x => f x)).symm

private theorem testing_exp_bound : Real.exp (-(9 / 8)) ≤ (1 : ℝ) / 3 := by
  have h : (3 : ℝ) ≤ Real.exp (9 / 8) := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9, Real.add_one_le_exp (1 / 8)]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h

/-- The sum of the two likelihood-ratio errors is at most one third. -/
theorem testing_overlap (P Q : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hp1 : ∑ x, P x = 1) (hq1 : ∑ x, Q x = 1) (N : ℕ)
    (hN : 9 ≤ (N : ℝ) * (∑ x, |P x - Q x|) ^ 2) :
    (∑ y : Fin N → X, min (∏ i, P (y i)) (∏ i, Q (y i))) ≤ (1 : ℝ) / 3 := by
  let f := fun x => Real.sqrt (P x) * Real.sqrt (Q x)
  let d := ∑ x, |P x - Q x|
  have hf (x : X) : 0 ≤ f x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpair (y : Fin N → X) :
      min (∏ i, P (y i)) (∏ i, Q (y i)) ≤ ∏ i, f (y i) := by
    have h0 : 0 ≤ ∏ i, f (y i) := Finset.prod_nonneg fun i _ => hf (y i)
    have hsq : (∏ i, f (y i)) ^ 2 = (∏ i, P (y i)) * (∏ i, Q (y i)) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        simp only [f, mul_pow, Real.sq_sqrt (hp _), Real.sq_sqrt (hq _)]
    have hp0 : 0 ≤ ∏ i, P (y i) := Finset.prod_nonneg fun i _ => hp (y i)
    have hq0 : 0 ≤ ∏ i, Q (y i) := Finset.prod_nonneg fun i _ => hq (y i)
    rcases le_total (∏ i, P (y i)) (∏ i, Q (y i)) with h | h
    · rw [min_eq_left h]
      nlinarith only [h0, hsq, mul_le_mul_of_nonneg_left h hp0]
    · rw [min_eq_right h]
      nlinarith only [h0, hsq, mul_le_mul_of_nonneg_left h hq0]
  have ha : (∑ x, f x) ≤ Real.exp (-(d ^ 2 / 8)) := by
    refine (testing_affinity P Q hp hq hp1 hq1).trans ?_
    change 1 - d ^ 2 / 8 ≤ _
    linarith only [Real.add_one_le_exp (-(d ^ 2 / 8))]
  calc
    _ ≤ ∑ y : Fin N → X, ∏ i, f (y i) := Finset.sum_le_sum fun y _ => hpair y
    _ = (∑ x, f x) ^ N := testing_tensor_sum f N
    _ ≤ Real.exp (-(d ^ 2 / 8)) ^ N :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hf x) ha N
    _ = Real.exp (N * (-(d ^ 2 / 8))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(9 / 8)) := by
      apply Real.exp_le_exp.mpr
      change 9 ≤ (N : ℝ) * d ^ 2 at hN
      linarith only [hN]
    _ ≤ _ := testing_exp_bound

/-- The likelihood-ratio decision favors `P` in a tie. Both hypotheses
have individual success probability at least two thirds. -/
theorem testing_success (P Q : X → ℝ) (hp : ∀ x, 0 ≤ P x) (hq : ∀ x, 0 ≤ Q x)
    (hp1 : ∑ x, P x = 1) (hq1 : ∑ x, Q x = 1) (N : ℕ)
    (hN : 9 ≤ (N : ℝ) * (∑ x, |P x - Q x|) ^ 2) :
    (2 / 3 : ℝ) ≤ ∑ y : Fin N → X,
      (if (∏ i, Q (y i)) ≤ (∏ i, P (y i)) then ∏ i, P (y i) else 0) ∧
    (2 / 3 : ℝ) ≤ ∑ y : Fin N → X,
      (if (∏ i, Q (y i)) ≤ (∏ i, P (y i)) then 0 else ∏ i, Q (y i)) := by
  let p := fun y : Fin N → X => ∏ i, P (y i)
  let q := fun y : Fin N → X => ∏ i, Q (y i)
  have h := testing_overlap P Q hp hq hp1 hq1 N hN
  change (∑ y, min (p y) (q y)) ≤ 1 / 3 at h
  have hp0 (y) : 0 ≤ p y := Finset.prod_nonneg fun i _ => hp (y i)
  have hq0 (y) : 0 ≤ q y := Finset.prod_nonneg fun i _ => hq (y i)
  constructor
  · have he : (∑ y, p y) ≤ (∑ y, min (p y) (q y)) +
        ∑ y, (if q y ≤ p y then p y else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hy
      · rw [min_eq_right hy]
        exact le_add_of_nonneg_left (hq0 y)
      · rw [min_eq_left (le_of_not_ge hy), add_zero]
    have hm : (∑ y, p y) = 1 := by rw [show (∑ y, p y) = _ from testing_tensor_sum P N, hp1, one_pow]
    change 2 / 3 ≤ ∑ y, if q y ≤ p y then p y else 0
    linarith only [h, he, hm]
  · have he : (∑ y, q y) ≤ (∑ y, min (p y) (q y)) +
        ∑ y, (if q y ≤ p y then 0 else q y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hy
      · rw [min_eq_right hy, add_zero]
      · rw [min_eq_left (le_of_not_ge hy)]
        exact le_add_of_nonneg_left (hp0 y)
    have hm : (∑ y, q y) = 1 := by rw [show (∑ y, q y) = _ from testing_tensor_sum Q N, hq1, one_pow]
    change 2 / 3 ≤ ∑ y, if q y ≤ p y then 0 else q y
    linarith only [h, he, hm]

end FiniteTesting
end SqueezeSense
end

-- UpperV
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

private theorem tableV_budget {T : ℕ} {z : ℝ} (hz : 1 ≤ z)
    {p q : PMF (Fin T → Bool)} (hne : p ≠ q) :
    9 ≤ (nTableV z p q : ℝ) *
      (∑ y, |noisyBlockLaw (epsJ3 z) p y - noisyBlockLaw (epsJ3 z) q y|) ^ 2 := by
  have he := two_mul_epsJ3_le z hz
  have hr : 0 ≤ 1 - Real.exp (-z ^ 2 / 4) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hd := (tableV_l1_bounds hne).1
  have ha : (1 - Real.exp (-z ^ 2 / 4)) ^ T * l1Dist p q ≤
      ∑ y, |noisyBlockLaw (epsJ3 z) p y - noisyBlockLaw (epsJ3 z) q y| :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (by linarith : 1 -
      Real.exp (-z ^ 2 / 4) ≤ 1 - 2 * epsJ3 z) T) hd.le)
      (noisyBlockLaw_l1 _ (epsJ3_nonneg z) (by linarith) p q)
  have hh := (div_le_iff₀ (tableV_D_bounds hz hne).1).mp (Nat.le_ceil (9 / DTableV z p q))
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [DTableV, mul_comm 2 T, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ha _

theorem tableV_solves (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (p q : PMF (Fin T → Bool)) (hne : p ≠ q) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    Solves19 T (pulsedSig φ) p q (tableV z p q) := by
  let n := nTableV z p q
  let P := noisyBlockLaw (T := T) (epsJ3 z)
  have hn (r) : ∀ y, 0 ≤ P r y :=
    noisyBlockLaw_nonneg _ (epsJ3_nonneg z) (by
      have h := two_mul_epsJ3_le z hz
      have h' := Real.exp_le_one_iff.mpr (show -z ^ 2 / 4 ≤ 0 by nlinarith)
      linarith) r
  have h := testing_success _ _ (hn p) (hn q)
    (noisyBlockLaw_sum _ p) (noisyBlockLaw_sum _ q) n (tableV_budget hz hne)
  have he (r : PMF (Fin T → Bool)) (a : Bool) :=
    readout_success (n := n) hT (htLaw r) _ (tableV_bit_meas z) _ (hn r)
      (tableV_one_block z hz r) (decTableV z p q n) (tableV z p q) φ
      (tableV_acc hφ z (n*T) (decTableV z p q n)) a
  have hdec (x : Fin n → Fin T → Bool) :
      decTableV z p q n (List.ofFn ((blocksEquiv n T).symm x)) =
        decide (¬ (∏ j, P q (x j)) ≤ (∏ j, P p (x j))) := by
    simp only [decTableV, blockBits_ofFn, Equiv.apply_symm_apply, P]
  constructor
  · apply success_of_real (he p false)
    simpa only [hdec, decide_eq_false_iff_not, not_not] using h.1
  · apply success_of_real (he q true)
    simpa only [hdec, decide_eq_true_eq, ite_not] using h.2

end SqueezeSense
end

-- Classical
section
namespace SqueezeSense

/-! Theorem 58, exact sign samples. The product of the common parts of p and q
is a subprobability measure dominated by both product laws. Its mass cannot
exceed the sum of the two error probabilities, even for randomized tests. -/

private lemma pmf_total_real {A : Type} [Fintype A] (p : PMF A) :
    ∑ x, (p x).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x), h, ENNReal.toReal_one]

private lemma tensor_total_real {A : Type} [Fintype A] (f : A → ℝ) (N : ℕ) :
    ∑ x : Fin N → A, ∏ j, f (x j) = (∑ a, f a) ^ N := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin N => A) (fun _ a => f a)).symm

private lemma sum_common_part {T : ℕ} (p q : PMF (Fin T → Bool)) :
    (∑ x, min (p x).toReal (q x).toReal) = 1 - l1Dist p q / 2 := by
  have hmin (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [hmin, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    pmf_total_real, l1Dist]
  ring

/-- Both conclusions in the classical converse follow from this stronger
finite-sample bound on the mass shared by the two experiments. -/
theorem classical_overlap (T : ℕ) (p q : PMF (Fin T → Bool)) (N : ℕ)
    (δ : (Fin N → Fin T → Bool) → ℝ) (hδ : ∀ x, 0 ≤ δ x ∧ δ x ≤ 1)
    (hp : (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x))
    (hq : (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x) :
    (1 - l1Dist p q / 2) ^ N ≤ 2 / 3 := by
  let r (a : Fin T → Bool) := min (p a).toReal (q a).toReal
  have hr (a) : 0 ≤ r a := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have H : (∑ x : Fin N → Fin T → Bool, ∏ j, r (x j)) ≤
      ∑ x : Fin N → Fin T → Bool,
        ((∏ j, (p (x j)).toReal) - (∏ j, (p (x j)).toReal) * (1 - δ x) +
         ((∏ j, (q (x j)).toReal) - (∏ j, (q (x j)).toReal) * δ x)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have P : (∏ j, r (x j)) ≤ ∏ j, (p (x j)).toReal :=
      Finset.prod_le_prod (fun j _ => hr _) (fun j _ => min_le_left _ _)
    have Q : (∏ j, r (x j)) ≤ ∏ j, (q (x j)).toReal :=
      Finset.prod_le_prod (fun j _ => hr _) (fun j _ => min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_right P (hδ x).1,
      mul_le_mul_of_nonneg_right Q (sub_nonneg.mpr (hδ x).2)]
  rw [tensor_total_real r, show ∑ a, r a = 1 - l1Dist p q / 2 from sum_common_part p q,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    tensor_total_real (fun a => (p a).toReal), tensor_total_real (fun a => (q a).toReal),
    pmf_total_real, pmf_total_real, one_pow] at H
  linarith only [H, hp, hq]

/-- A linear necessary condition, by Bernoulli's inequality. -/
theorem classical_linear (T : ℕ) (p q : PMF (Fin T → Bool)) (N : ℕ)
    (δ : (Fin N → Fin T → Bool) → ℝ) (hδ : ∀ x, 0 ≤ δ x ∧ δ x ≤ 1)
    (hp : (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x))
    (hq : (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x) :
    2 / 3 ≤ (N : ℝ) * l1Dist p q := by
  have h0 : 0 ≤ 1 - l1Dist p q / 2 := by
    rw [← sum_common_part p q]
    exact Finset.sum_nonneg fun _ _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h := (one_add_mul_sub_le_pow (show -1 ≤ 1 - l1Dist p q / 2 by linarith) N).trans
    (classical_overlap T p q N δ hδ hp hq)
  linarith only [h]

theorem classical_log (T : ℕ) (p q : PMF (Fin T → Bool)) (_hne : p ≠ q) (N : ℕ)
    (δ : (Fin N → Fin T → Bool) → ℝ) (hδ : ∀ x, 0 ≤ δ x ∧ δ x ≤ 1)
    (hp : (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x))
    (hq : (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x) :
    Real.log (9 / 8) / (2 * Real.log (1 / (1 - l1Dist p q / 2))) ≤ N := by
  have h0 : 0 ≤ 1 - l1Dist p q / 2 := by
    rw [← sum_common_part p q]
    exact Finset.sum_nonneg fun _ _ => le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rcases h0.eq_or_lt with h | h
  · rw [← h, div_zero, Real.log_zero, mul_zero, div_zero]
    exact Nat.cast_nonneg N
  have h1 := classical_overlap T p q N δ hδ hp hq
  have h2 := Real.log_le_log (pow_pos h N) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)
  have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
  rw [one_div, Real.log_inv]
  have h5 : Real.log (1 - l1Dist p q / 2) < 0 := by
    by_contra! hn
    linarith only [h2, h3, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hn]
  apply (div_le_iff₀ (by linarith : 0 < 2 * -Real.log (1 - l1Dist p q / 2))).mpr
  linarith only [h2, h3, h4]

theorem classical_exp (α : ℝ) (_hα : 0 < α) (T : ℕ) (p q : PMF (Fin T → Bool))
    (_hne : p ≠ q) (hd : l1Dist p q ≤ Real.exp (-α * T)) (N : ℕ)
    (δ : (Fin N → Fin T → Bool) → ℝ) (hδ : ∀ x, 0 ≤ δ x ∧ δ x ≤ 1)
    (hp : (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x))
    (hq : (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x) :
    Real.log (9 / 8) / 2 * Real.exp (α * T) ≤ N := by
  have h := (classical_linear T p q N δ hδ hp hq).trans
    (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at h
  apply (le_div_iff₀ (Real.exp_pos _)).mp
  exact le_trans (by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)]) h

end SqueezeSense
end

-- Locality
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

/-! Finite sensing windows. No regularity of the control policy beyond the
protocol definition is needed to prove locality of the outcome law. -/

private lemma pulse_window {φ : ℝ → ℝ} (hφ : IsPulseShape φ) {L : ℕ} (m m' : ℕ → ℝ)
    (hm : ∀ i, i < L → m i = m' i) :
    Set.EqOn (pulsedSig φ m) (pulsedSig φ m') (Set.Iic (L : ℝ)) := by
  have ho : Set.EqOn φ (fun _ => 0) (Set.Iio 0) :=
    fun x hx => hφ.2.1 x (fun hx' => (not_lt_of_ge hx'.1) hx)
  have hc := ho.closure hφ.1 continuous_const
  rw [closure_Iio] at hc
  intro t ht
  change t ≤ (L : ℝ) at ht
  unfold pulsedSig
  refine tsum_congr fun i => ?_
  rcases lt_or_ge i L with hi | hi
  · rw [hm i hi]
  · have h0 : φ (t - i) = 0 := hc (sub_nonpos.mpr (ht.trans (Nat.cast_le.mpr hi)))
    rw [h0, mul_zero, mul_zero]

private lemma interval_local {f f' : ℝ → ℝ} {S a b : ℝ}
    (hf : Set.EqOn f f' (Set.Iic S)) (ha : a ≤ S) (hb : b ≤ S) :
    (∫ x in a..b, f x) = ∫ x in a..b, f' x := by
  apply intervalIntegral.integral_congr
  intro x hx
  apply hf
  rcases Set.mem_uIcc.mp hx with h | h
  · exact h.2.trans hb
  · exact h.2.trans ha

private lemma controls_local {f f' : ℝ → ℝ} {S : ℝ} (hf : Set.EqOn f f' (Set.Iic S))
    (t : ℝ) (cs : List Ctrl) (prev : ℝ) (μ : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hp : t + prev ≤ S) (hc : ∀ c ∈ cs, t + c.time ≤ S) :
    GaussExp.evolveAux f t cs prev μ R = GaussExp.evolveAux f' t cs prev μ R ∧
    t + (GaussExp.evolveAux f' t cs prev μ R).1 ≤ S := by
  induction cs generalizing prev μ R with
  | nil => exact ⟨rfl, hp⟩
  | cons c cs ih =>
    have h := hc c List.mem_cons_self
    simp only [GaussExp.evolveAux, interval_local hf hp h]
    exact ih _ _ _ h (fun c' hc' => hc c' (List.mem_cons_of_mem _ hc'))

private lemma experiment_local {f f' : ℝ → ℝ} {S t z : ℝ} (hf : Set.EqOn f f' (Set.Iic S))
    (e : GaussExp) (he : e.ValidSq z) (ht : t + e.dur ≤ S) :
    e.outcome t f = e.outcome t f' := by
  obtain ⟨h,hl⟩ := controls_local hf t e.ctrls 0 e.mean0 1
    ((add_le_add_right he.1.le t).trans ht) (fun c hc =>
      (add_le_add_right (he.2.2.2.2.1 c hc).2 t).trans ht)
  have hμ : e.outMean t f = e.outMean t f' := by
    simp only [GaussExp.outMean, h, interval_local hf hl ht]
  have hR : e.outCov t f = e.outCov t f' := by
    simp only [GaussExp.outCov, h]
  simp only [GaussExp.outcome, hμ, hR]

private lemma window_local {f f' : ℝ → ℝ} {z S : ℝ} {α : Type}
    (hf : Set.EqOn f f' (Set.Iic S)) (G : GTree α) (t : ℝ)
    (hG : G.Valid z S t) (g : α → ENNReal) :
    G.acc f g t = G.acc f' g t := by
  induction G generalizing t with
  | stop a => rfl
  | coin next ih =>
    rw [GTree.Valid] at hG
    simp only [GTree.acc]
    exact lintegral_congr fun y => ih y _ (hG y)
  | exp e next ih =>
    rw [GTree.Valid] at hG
    simp only [GTree.acc, experiment_local hf e hG.1 hG.2.1]
    exact lintegral_congr fun y => ih y _ (hG.2.2 y)

/-- All controls and observations are insensitive to coefficients whose pulses
start at or after the end of the sensing window. -/
theorem acc_local {T N : ℕ} {z S : ℝ} {φ : ℝ → ℝ} {G : GTree Bool}
    (hφ : IsPulseShape φ) (hG : IsGaussProtocol z S (pulsedSig φ) G)
    (hS : S ≤ ((N*T : ℕ) : ℝ)) (m m' : ℕ → ℝ) (hm : ∀ i, i < N*T → m i = m' i)
    (g : Bool → ENNReal) :
    G.acc (pulsedSig φ m) g 0 = G.acc (pulsedSig φ m') g 0 :=
  window_local ((pulse_window hφ m m' hm).mono (Set.Iic_subset_Iic.mpr hS)) G 0 hG.1 g

private lemma coin_mass : IsProbabilityMeasure coinLaw := by
  constructor
  rw [coinLaw, Measure.restrict_apply_univ]
  let S := Set.Icc (0 : Fin 2 → ℝ) 1
  have hs : MeasurableSet S := measurableSet_Icc
  have hset : {y : E2 | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1} =
      WithLp.ofLp ⁻¹' S := by
    ext y
    change (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) ↔
      (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ 1)
    simp only [Fin.forall_fin_two]
    tauto
  rw [hset, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hs.nullMeasurableSet]
  simp [S, Real.volume_Icc_pi]

private lemma outcome_mass (e : GaussExp) (t : ℝ) (f : ℝ → ℝ) :
    IsProbabilityMeasure (e.outcome t f) := by
  unfold GaussExp.outcome
  split
  · infer_instance
  · apply Measure.isProbabilityMeasure_map
    apply Continuous.aemeasurable
    unfold vec2
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const

private lemma answer_total (f : ℝ → ℝ) (G : GTree Bool) (h : G.Meas) (t : ℝ) :
    G.acc f (Set.indicator {false} 1) t + G.acc f (Set.indicator {true} 1) t = 1 := by
  induction h generalizing t with
  | stop a => cases a <;> simp [GTree.acc]
  | coin next _ hm ih =>
    have := coin_mass
    rw [GTree.acc, GTree.acc, ← lintegral_add_left (hm f _ t)]
    simp only [ih, lintegral_const, measure_univ, mul_one]
  | exp e next _ hm ih =>
    have := outcome_mass e t f
    rw [GTree.acc, GTree.acc, ← lintegral_add_left (hm f _ (t + e.dur))]
    simp only [ih, lintegral_const, measure_univ, mul_one]

/-- The two conditional answer probabilities form a normalized binary test. -/
theorem acc_total {z S : ℝ} {φ : ℝ → ℝ} {G : GTree Bool}
    (hG : IsGaussProtocol z S (pulsedSig φ) G) (m : ℕ → ℝ) :
    G.acc (pulsedSig φ m) (Set.indicator {false} 1) 0 +
    G.acc (pulsedSig φ m) (Set.indicator {true} 1) 0 = 1 :=
  answer_total _ _ hG.2.1 0

end SqueezeSense
end

-- Mixture
section
open MeasureTheory
namespace SqueezeSense

/-- Integrating over the first `N` blocks is the discrete mixture over the
exact signs of those blocks, with a common auxiliary law for the amplitudes. -/
theorem ht_mixture {T N : ℕ} (p : PMF (Fin T → Bool))
    (f : (Fin N → Fin T → ℝ) → ENNReal) (hf : Measurable f) :
    (∫⁻ b, f b ∂Measure.pi (fun _ => (htLaw p : Measure (Fin T → ℝ)))) =
    ∑ x : Fin N → Fin T → Bool, (∏ i, p (x i)) *
      ∫⁻ a : Fin N → Fin T → ℝ, f (fun j => signedAmp (x j, a j))
        ∂Measure.pi (fun _ => Measure.pi (fun _ : Fin T => (ampLaw : Measure ℝ))) := by
  let μ : Measure (Fin T → Bool) := p.toMeasure
  let ν : Measure (Fin T → ℝ) := Measure.pi fun _ : Fin T => (ampLaw : Measure ℝ)
  let U : (Fin N → (Fin T → Bool) × (Fin T → ℝ)) → Fin N → Fin T → ℝ :=
    fun b j => signedAmp (b j)
  have hu : MeasurePreserving U (Measure.pi fun _ => μ.prod ν)
      (Measure.pi fun _ => (htLaw p : Measure (Fin T → ℝ))) := by
    refine ⟨measurable_pi_lambda _ fun j => measurable_signedAmp.comp (measurable_pi_apply j), ?_⟩
    exact Measure.pi_map_pi (μ := fun _ : Fin N => μ.prod ν)
      (f := fun _ => signedAmp) (fun _ => measurable_signedAmp.aemeasurable)
  have he := (measurePreserving_arrowProdEquivProdArrow (Fin T → Bool) (Fin T → ℝ)
    (Fin N) (fun _ => μ) (fun _ => ν)).symm _
  have h := hu.comp he
  rw [← h.lintegral_comp hf]
  refine (lintegral_prod _ ?_).trans ?_
  · exact (hf.comp h.measurable).aemeasurable
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Measure.pi_singleton]
  have hs (w : Fin T → Bool) : μ {w} = p w :=
    p.toMeasure_apply_singleton _ (measurableSet_singleton _)
  simp only [hs]
  rfl

end SqueezeSense
end

-- Converse
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

/-- A Gaussian test of duration at most `NT` is a randomized test on `N` exact
sign blocks. The same randomization law works under both hypotheses. -/
theorem classical_simulation {T N : ℕ} (hT : 1 ≤ T) {z S : ℝ} {φ : ℝ → ℝ}
    {G : GTree Bool} (hφ : IsPulseShape φ) (hG : IsGaussProtocol z S (pulsedSig φ) G)
    (hS : S ≤ ((N*T : ℕ) : ℝ)) (p q : PMF (Fin T → Bool))
    (hs : Solves19 T (pulsedSig φ) p q G) :
    ∃ δ : (Fin N → Fin T → Bool) → ℝ, (∀ x, 0 ≤ δ x ∧ δ x ≤ 1) ∧
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x) ∧
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x := by
  let pad : (Fin N → Fin T → ℝ) → ℕ → ℝ :=
    fun b => blocksToSeq T (fun j => if h : j < N then b ⟨j,h⟩ else 0)
  let outcomeAt (u : Bool) (b : Fin N → Fin T → ℝ) :=
    G.acc (pulsedSig φ (pad b)) (Set.indicator {u} 1) 0
  have hm (u : Bool) : Measurable (outcomeAt u) :=
    (hG.2.2 (Set.indicator {u} 1)).comp measurable_prefixBlocks
  let amp : Measure (Fin N → Fin T → ℝ) :=
    Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin T => (ampLaw : Measure ℝ)
  have hamp : IsProbabilityMeasure amp := by unfold amp; infer_instance
  let signed (x : Fin N → Fin T → Bool) (a : Fin N → Fin T → ℝ) (j : Fin N) :=
    signedAmp (x j, a j)
  have hsig (x) : Measurable (signed x) := measurable_pi_lambda _ fun j =>
    measurable_signedAmp.comp (measurable_const.prodMk (measurable_pi_apply j))
  let η (u : Bool) (x : Fin N → Fin T → Bool) :=
    ∫⁻ a, outcomeAt u (signed x a) ∂amp
  have htotal (x) : η false x + η true x = 1 := by
    unfold η
    have hmeas : Measurable (fun a => outcomeAt false (signed x a)) := (hm false).comp (hsig x)
    rw [← lintegral_add_left hmeas]
    calc
      _ = ∫⁻ _a, (1 : ENNReal) ∂amp := lintegral_congr fun a =>
        acc_total hG (pad (signed x a))
      _ = 1 := by simp
  have hfin (u x) : η u x ≠ ⊤ := by
    have h := ENNReal.add_ne_top.mp (show η false x + η true x ≠ ⊤ by rw [htotal]; simp)
    cases u
    · exact h.1
    · exact h.2
  have hr (x) : (η false x).toReal + (η true x).toReal = 1 := by
    rw [← ENNReal.toReal_add (hfin _ _) (hfin _ _), htotal, ENNReal.toReal_one]
  have htest (u : Bool) (r : PMF (Fin T → Bool))
      (h : (2 / 3 : ENNReal) ≤ success G (pulsedSig φ) (blockSignal T (htLaw r)) {u}) :
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (r (x j)).toReal) * (η u x).toReal := by
    have hh : (2 / 3 : ENNReal) ≤ ∑ x, (∏ j, r (x j)) * η u x := by
      unfold success at h
      exact h.trans_eq ((htSignal_eq (N := N) hT r _ (hG.2.2 (Set.indicator {u} 1))
        (fun m m' he => acc_local hφ hG hS m m' he _)).trans (ht_mixture r _ (hm u)))
    have hnt (x : Fin N → Fin T → Bool) (_ : x ∈ Finset.univ) : (∏ j, r (x j)) * η u x ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.prod_ne_top fun j _ => r.apply_ne_top _) (hfin u x)
    have hy := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hnt) hh
    rw [ENNReal.toReal_sum hnt] at hy
    simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_mul,
      ENNReal.toReal_prod] using hy
  refine ⟨fun x => (η true x).toReal, fun x => ⟨ENNReal.toReal_nonneg, ?_⟩, ?_,
    htest true q hs.2⟩
  · linarith only [hr x, ENNReal.toReal_nonneg (a := η false x)]
  · have hsub (x) : 1 - (η true x).toReal = (η false x).toReal := by linarith only [hr x]
    simp only [hsub]
    exact htest false p hs.1

/-- Theorem 58, converse for any Gaussian protocol, including adaptive
policies. Success forces the number of accessed blocks to be positive. -/
theorem tableV_converse (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (_hz : 1 ≤ z)
    (p q : PMF (Fin T → Bool)) (hne : p ≠ q) (φ : ℝ → ℝ) (hφ : IsPulseShape φ)
    (S : ℝ) (G : GTree Bool) (hG : IsGaussProtocol z S (pulsedSig φ) G)
    (hs : Solves19 T (pulsedSig φ) p q G) :
    Real.log (9 / 8) / (2 * Real.log (1 / (1 - l1Dist p q / 2))) ≤ (⌈S / T⌉ : ℝ) ∧
      ∀ α : ℝ, 0 < α → l1Dist p q ≤ Real.exp (-α * T) →
        (T : ℝ) * (Real.log (9 / 8) / 2 * Real.exp (α * T) - 1) ≤ S := by
  let N := ⌈S / T⌉₊
  have hT' : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hS : S ≤ ((N * T : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact (div_le_iff₀ hT').mp (Nat.le_ceil _)
  obtain ⟨δ,hδ,hp,hq⟩ := classical_simulation hT hφ hG hS p q hs
  have hN : 0 < N := by
    have h := classical_linear T p q N δ hδ hp hq
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at h
    norm_num at h
  have hdiv : 0 ≤ S / T := (Nat.ceil_pos.mp hN).le
  constructor
  · rw [← Int.natCast_ceil_eq_ceil hdiv, Int.cast_natCast]
    exact classical_log T p q hne N δ hδ hp hq
  · intro α hα hd
    have h := classical_exp α hα T p q hne hd N δ hδ hp hq
    have hbound : (N : ℝ) < S / T + 1 := Nat.ceil_lt_add_one hdiv
    rw [mul_comm]
    exact (le_div_iff₀ hT').mp (by linarith only [h, hbound])

end SqueezeSense
end

open SqueezeSense MeasureTheory ProbabilityTheory

theorem solution :
    (∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ p q : PMF (Fin T → Bool), p ≠ q →
      ∀ (φ : ℝ → ℝ), IsPulseShape φ →
        IsGaussProtocol z ((nTableV z p q * T : ℕ) : ℝ) (pulsedSig φ) (tableV z p q) ∧
          Solves19 T (pulsedSig φ) p q (tableV z p q) ∧
          ((nTableV z p q * T : ℕ) : ℝ) ≤
            12 * T / ((1 - Real.exp (-z ^ 2 / 4)) ^ (2 * T) * l1Dist p q ^ 2)) ∧
    (∀ (zf : ℕ → ℝ), (∀ T, 1 ≤ zf T) →
      Filter.Tendsto (fun T : ℕ => zf T / Real.sqrt (Real.log T)) Filter.atTop Filter.atTop →
      ∀ (p q : (T : ℕ) → PMF (Fin T → Bool)), (∀ T : ℕ, 1 ≤ T → p T ≠ q T) →
      (∃ K a : ℝ, 0 < K ∧ ∀ T : ℕ, 1 ≤ T → 1 / (K * (T : ℝ) ^ a) ≤ l1Dist (p T) (q T)) →
      ∃ (k : ℕ) (C : ℝ), ∀ T : ℕ, 1 ≤ T →
        ((nTableV (zf T) (p T) (q T) * T : ℕ) : ℝ) ≤ C * (T : ℝ) ^ k) ∧
    (∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 1 ≤ z → ∀ p q : PMF (Fin T → Bool), p ≠ q →
      ∀ (φ : ℝ → ℝ), IsPulseShape φ → ∀ (S : ℝ) (G : GTree Bool),
        IsGaussProtocol z S (pulsedSig φ) G → Solves19 T (pulsedSig φ) p q G →
        Real.log (9 / 8) / (2 * Real.log (1 / (1 - l1Dist p q / 2))) ≤ (⌈S / T⌉ : ℝ) ∧
          ∀ α : ℝ, 0 < α → l1Dist p q ≤ Real.exp (-α * T) →
            (T : ℝ) * (Real.log (9 / 8) / 2 * Real.exp (α * T) - 1) ≤ S) ∧
    (∀ (T : ℕ) (p q : PMF (Fin T → Bool)), p ≠ q → ∀ (N : ℕ)
      (δ : (Fin N → Fin T → Bool) → ℝ), (∀ x, 0 ≤ δ x ∧ δ x ≤ 1) →
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x) →
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x →
      Real.log (9 / 8) / (2 * Real.log (1 / (1 - l1Dist p q / 2))) ≤ N) ∧
    (∀ (α : ℝ), 0 < α → ∀ (T : ℕ) (p q : PMF (Fin T → Bool)), p ≠ q →
      l1Dist p q ≤ Real.exp (-α * T) → ∀ (N : ℕ) (δ : (Fin N → Fin T → Bool) → ℝ),
      (∀ x, 0 ≤ δ x ∧ δ x ≤ 1) →
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (p (x j)).toReal) * (1 - δ x) →
      (2 / 3 : ℝ) ≤ ∑ x, (∏ j, (q (x j)).toReal) * δ x →
      Real.log (9 / 8) / 2 * Real.exp (α * T) ≤ N) := by
  refine ⟨?_, tableV_poly, tableV_converse, classical_log, classical_exp⟩
  intro T hT z hz p q hne φ hφ
  exact ⟨tableV_protocol T z hz p q φ hφ, tableV_solves T hT z hz p q hne φ hφ,
    tableV_time T hT z hz p q hne⟩
