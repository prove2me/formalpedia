-- Prove2me | solution 1 for SqueezeSense.theorem_51
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:17:03.218612+00:00
-- url     : https://prove2.me/submissions/103c055d-cee5-4a03-a676-7d2261ce3637

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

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

theorem tableI_acc {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (z : ℝ) (L : ℕ)
    (dec : List Bool → α) (g : α → ENNReal) (m : ℕ → ℝ) :
    (readoutTree (.half 1 0 (1 / 2)) (List.replicate L (unitReadoutExp z)) dec).acc
      (pulsedSig φ m) g 0 =
      ∑ x : Fin L → Bool, (∏ i : Fin L, gaussianReal (m i) (Real.toNNReal (1 / (2 * z ^ 2)))
        {u : ℝ | decide (1 / 2 < u) = x i}) * g (dec (List.ofFn x)) := by
  simpa [BitTest.eval, vec2] using
    readoutTree_acc_product hφ z (.half 1 0 (1 / 2)) (measurable_half_readout _ _ _) L dec g m 0

theorem tableII_protocol (T : ℕ) (hT : 1 ≤ T) (z : ℝ)
    (hz : 2 * Real.sqrt (2 * Real.log (10 * T)) ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    IsGaussProtocol z (25 * (T : ℝ) ^ 2) (pulsedSig φ) (tableII T z) := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ 10 * T by linarith)
  have hs : 1 ≤ Real.sqrt (2 * Real.log (10 * T)) :=
    (Real.le_sqrt (by norm_num) (by linarith [Real.log_two_gt_d9])).mpr
      (by linarith [Real.log_two_gt_d9])
  have hz' : 1 ≤ z := by linarith
  rw [show 25 * (T : ℝ) ^ 2 = ((25 * T * T : ℕ) : ℝ) by push_cast; ring]
  exact unitReadout_protocol hφ hz' _ (measurable_half_readout _ _ _) _ _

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

-- ParityGaussian
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

noncomputable def epsI (z : ℝ) : ℝ :=
  (gaussianReal 0 (Real.toNNReal (1 / (2 * z ^ 2))) (Set.Ioi (1 / 2))).toReal

theorem epsI_nonneg (z : ℝ) : 0 ≤ epsI z := ENNReal.toReal_nonneg

theorem two_mul_epsI_le (z : ℝ) (hz : 1 ≤ z) : 2 * epsI z ≤ Real.exp (-z ^ 2 / 4) := by
  unfold epsI
  linarith [bit_gaussian_tail z hz (1 / 2) le_rfl]

theorem tableI_bit_meas (z : ℝ) (y : Bool) :
    Measurable fun m : ℝ => gaussianReal m (Real.toNNReal (1 / (2 * z ^ 2)))
      {u : ℝ | decide (1 / 2 < u) = y} := by
  have hs : MeasurableSet {u : ℝ | decide (1 / 2 < u) = y} := by
    cases y <;> simp <;> measurability
  exact (Measure.measurable_coe hs).comp
    (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))

theorem tableI_bit (z : ℝ) (hz : 1 ≤ z) (x y : Bool) :
    (gaussianReal (bit x) (Real.toNNReal (1 / (2 * z ^ 2)))
        {u : ℝ | decide (1 / 2 < u) = y}).toReal =
      if y = x then 1 - epsI z else epsI z := by
  let v := Real.toNNReal (1 / (2 * z ^ 2))
  have hz' : 0 < z := by linarith
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  let : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have he : gaussianReal 1 v (Set.Ioi (1 / 2)) = gaussianReal 0 v (Set.Ioi (1 / 2))ᶜ := by
    have h := gaussianReal_map_const_sub (μ := 0) (v := v) 1
    rw [sub_zero] at h
    rw [← h, Measure.map_apply (by fun_prop) measurableSet_Ioi, Set.compl_Ioi,
      ← measure_congr Iio_ae_eq_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> linarith
  have h0 (a : ℝ) : (gaussianReal a v (Set.Ioi (1 / 2))ᶜ).toReal =
      1 - (gaussianReal a v (Set.Ioi (1 / 2))).toReal := probReal_compl_eq_one_sub measurableSet_Ioi
  have hc : {u : ℝ | decide (1 / 2 < u) = false} = (Set.Ioi (1 / 2))ᶜ := by ext; simp
  have ht : {u : ℝ | decide (1 / 2 < u) = true} = Set.Ioi (1 / 2) := by ext; simp
  unfold epsI
  change (gaussianReal (bit x) v _).toReal = _
  cases x <;> cases y <;>
    simp only [bit, Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
      hc, ht, h0, he, sub_sub_cancel] <;> rfl

theorem tableI_bit_enn (z : ℝ) (hz : 1 ≤ z) (x y : Bool) :
    gaussianReal (bit x) (Real.toNNReal (1 / (2 * z ^ 2)))
        {u : ℝ | decide (1 / 2 < u) = y} =
      ENNReal.ofReal (if y = x then 1 - epsI z else epsI z) := by
  rw [← tableI_bit z hz x y, ENNReal.ofReal_toReal (measure_ne_top _ _)]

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

private theorem bscForward_sum (ε : ℝ) (x : Bool) :
    ∑ y, bscForward ε x y = 1 := by
  cases x <;> simp [bscForward]

private theorem bsc_mass (ε : ℝ) (x : Fin T → Bool) :
    ∑ y : Fin T → Bool, ∏ i, bscForward ε (x i) (y i) = 1 := by
  rw [← Fintype.prod_sum (fun i y => bscForward ε (x i) y)]
  simp only [bscForward_sum, Finset.prod_const_one]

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

end SqueezeSense
end

-- ParityMean
section
namespace SqueezeSense

noncomputable def parityPMF (T : ℕ) (s : Fin T → Bool) :=
  PMF.uniformOfFinset (parityClass s) (show (parityClass s).Nonempty from ⟨_, zero_mem_parityClass s⟩)

variable {T : ℕ}

/-- A single factor of a Walsh character. -/
private def walshFactor (x r : Bool) : ℝ := if x && r then -1 else 1

private theorem walshSign_factors (x r : Fin T → Bool) :
    walshSign x r = ∏ i, walshFactor (x i) (r i) := by
  unfold walshFactor
  rw [← Finset.prod_filter, Finset.prod_const]
  change walshSign x r = (-1 : ℝ) ^ dotNat x r
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (dotNat x r) with h | h <;> simp [walshSign, dotOdd, h]

private theorem walshSign_cancel (s r : Fin T → Bool) (hne : r ≠ s) :
    ∑ x, walshSign x s * walshSign x r = 0 := by
  simp_rw [walshSign_factors, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => walshFactor x (s i) * walshFactor x (r i))]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases hs : s i <;> cases hr : r i <;> simp [hs, hr, walshFactor] at hi ⊢

/-- All nontrivial Walsh coefficients of the parity distribution vanish
    except at the planted parity, where the character equals one. -/
theorem parityPMF_walsh (s r : Fin T → Bool) (hr : r ≠ zeroStr T) :
    ∑ x, (parityPMF T s x).toReal * walshSign x r = if r = s then 1 else 0 := by
  split_ifs with h
  · subst r
    have hmass := (parityPMF T s).tsum_coe
    rw [tsum_fintype] at hmass
    have hu : (∑ x, (parityPMF T s x).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun x _ => (parityPMF T s).apply_ne_top x),
        hmass, ENNReal.toReal_one]
    refine Eq.trans ?_ hu
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hx : dotOdd x s <;> simp [parityPMF, PMF.uniformOfFinset_apply, parityClass,
      walshSign, hx]
  · have hc : ∑ x, walshSign x r = 0 := by
      have hz (x : Fin T → Bool) : walshSign x (zeroStr T) = 1 := by
        simp [walshSign, zeroStr, dotOdd, dotNat]
      simpa only [hz, one_mul] using walshSign_cancel (zeroStr T) r hr
    let c : ℝ := (((parityClass s).card : ENNReal)⁻¹).toReal / 2
    have hsplit (x : Fin T → Bool) : (parityPMF T s x).toReal * walshSign x r =
        c * (walshSign x r + walshSign x s * walshSign x r) := by
      rw [parityPMF, PMF.uniformOfFinset_apply (s := parityClass s) ⟨_,zero_mem_parityClass s⟩ x]
      cases hx : dotOdd x s <;> cases hy : dotOdd x r <;>
        simp [parityClass, walshSign, c, hx, hy] <;> ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, hc, walshSign_cancel s r h]
    ring

private theorem walshFactor_bsc (ε : ℝ) (x r : Bool) :
    (∑ y : Bool, (if y = x then 1 - ε else ε) * walshFactor y r) =
      (if r then 1 - 2 * ε else 1) * walshFactor x r := by
  cases x <;> cases r <;> simp [walshFactor] <;> ring

private theorem walsh_bsc_product (ε : ℝ) (x r : Fin T → Bool) :
    (∑ y : Fin T → Bool, (∏ i, if y i = x i then 1 - ε else ε) * walshSign y r) =
      (1 - 2 * ε) ^ hw r * walshSign x r := by
  simp_rw [walshSign_factors, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i y => (if y = x i then 1 - ε else ε) * walshFactor y (r i))]
  simp_rw [walshFactor_bsc]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]
  rfl

theorem noisyBlockLaw_walsh (ε : ℝ) (p : PMF (Fin T → Bool)) (r : Fin T → Bool) :
    ∑ y, noisyBlockLaw ε p y * walshSign y r =
      (1 - 2 * ε) ^ hw r * ∑ x, (p x).toReal * walshSign x r := by
  unfold noisyBlockLaw
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, walsh_bsc_product]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Exact expected fraction of even parity tests after independent bit errors. -/
theorem parity_mean (ε : ℝ) (_hε : 0 ≤ ε) (_hε' : ε ≤ 1/2)
    (s r : Fin T → Bool) (hr : r ≠ zeroStr T) :
    (∑ y, if dotOdd y r = false then noisyBlockLaw ε (parityPMF T s) y else 0) =
      1/2 + (if r = s then (1-2*ε) ^ hw r / 2 else 0) := by
  let f := noisyBlockLaw ε (parityPMF T s)
  have heven (y : Fin T → Bool) :
      (if dotOdd y r = false then f y else 0) = (f y + f y * walshSign y r) / 2 := by
    cases h : dotOdd y r <;> simp [walshSign, h]
  change (∑ y, if dotOdd y r = false then f y else 0) = _
  simp_rw [heven, ← Finset.sum_div, Finset.sum_add_distrib]
  dsimp only [f]
  rw [noisyBlockLaw_sum, noisyBlockLaw_walsh, parityPMF_walsh s r hr]
  split_ifs <;> ring

end SqueezeSense
end

-- ParityBlock
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

/-- The noiseless parity block is a random point of the binary hyperplane. Integrating
the conditional law of the threshold bits thus gives its binary symmetric channel image. -/
theorem tableI_one_block {T : ℕ} (z : ℝ) (hz : 1 ≤ z) (s y : Fin T → Bool) :
    (∫⁻ b, ∏ i : Fin T, gaussianReal (b i) (Real.toNNReal (1 / (2 * z ^ 2)))
        {u : ℝ | decide (1 / 2 < u) = y i} ∂(parityLaw T s : Measure (Fin T → ℝ))) =
    ENNReal.ofReal (noisyBlockLaw (epsI z) (parityPMF T s) y) := by
  let f (i : Fin T) (a : ℝ) := gaussianReal a (Real.toNNReal (1 / (2 * z ^ 2)))
    {u : ℝ | decide (1 / 2 < u) = y i}
  have hm : Measurable fun b : Fin T → ℝ => ∏ i, f i (b i) :=
    Finset.measurable_prod _ fun i _ => (tableI_bit_meas z (y i)).comp (measurable_pi_apply i)
  have hn (x : Fin T → Bool) (i : Fin T) :
      0 ≤ if y i = x i then 1 - epsI z else epsI z := by
    split
    · have h := two_mul_epsI_le z hz
      have h' : Real.exp (-z ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith
    · exact epsI_nonneg z
  change (∫⁻ b : Fin T → ℝ, ∏ i, f i (b i) ∂(parityPMF T s).toMeasure.map bitsToReal) = _
  rw [lintegral_map hm (measurable_of_countable bitsToReal)]
  change (∫⁻ x, ∏ i, f i (bit (x i)) ∂(parityPMF T s).toMeasure) = _
  rw [lintegral_fintype, noisyBlockLaw, ENNReal.ofReal_sum_of_nonneg
    (fun x _ => mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ => hn x i))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(parityPMF T s).toMeasure_apply_singleton _ (measurableSet_singleton _),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ((parityPMF T s).apply_ne_top x),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hn x i), mul_comm]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => tableI_bit_enn z hz (x i) (y i))

end SqueezeSense
end

-- Attenuation
section
namespace SqueezeSense

theorem tableII_eps (T : ℕ) (hT : 1 ≤ T) (z : ℝ)
    (hz : 2 * Real.sqrt (2 * Real.log (10 * T)) ≤ z) :
    1 ≤ z ∧ epsI z ≤ 1 / (200 * (T : ℝ)^2) := by
  have htr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hpos : 0 < (10 : ℝ) * T := by linarith
  have hlog : 1 ≤ Real.log (10 * T) := by
    rw [← Real.exp_le_exp, Real.exp_log hpos]
    linarith [Real.exp_one_lt_d9]
  have hs := Real.sq_sqrt (show 0 ≤ 2 * Real.log (10 * T) by linarith)
  have hn := Real.sqrt_nonneg (2 * Real.log (10 * T))
  have hz1 : 1 ≤ z := by nlinarith
  refine ⟨hz1, ?_⟩
  have hb : Real.exp (-z ^ 2 / 4) ≤ Real.exp (-(Real.log (10 * T) + Real.log (10 * T))) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_le_sq₀ (show 0 ≤ 2 * Real.sqrt (2 * Real.log (10 * T)) by linarith)
      (show 0 ≤ z by linarith) |>.mpr hz]
  rw [Real.exp_neg, Real.exp_add, Real.exp_log hpos] at hb
  have he : ((10 : ℝ) * T * (10 * T))⁻¹ = 2 * (1 / (200 * (T : ℝ)^2)) := by
    field_simp
    ring
  rw [he] at hb
  linarith [two_mul_epsI_le z hz1]

end SqueezeSense
end

-- UpperI
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

lemma epsI_half {z : ℝ} (hz : 1 ≤ z) : epsI z ≤ 1/2 := by
  have he := two_mul_epsI_le z hz
  have h' := Real.exp_le_one_iff.mpr (show -z ^ 2 / 4 ≤ 0 by nlinarith)
  linarith

end SqueezeSense
end

-- Rank
section
namespace SqueezeSense
open Module

variable {T n : ℕ}

private def f2Vec (x : Fin T → Bool) : Fin T → ZMod 2 := fun i => if x i then 1 else 0

private lemma f2Vec_surj : Function.Surjective (f2Vec (T := T)) := by
  intro v
  refine ⟨fun i => decide (v i = 1), ?_⟩
  funext i
  have h : ∀ u : ZMod 2, (if decide (u = 1) then 1 else 0) = u := by decide
  exact h (v i)

private lemma f2Vec_ne_zero (s : Fin T → Bool) (hs : s ≠ zeroStr T) : f2Vec s ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hs
  intro he
  have hui := congrFun he i
  cases h : s i <;> simp [zeroStr, f2Vec, h] at hi hui

/-- A parity test is a homogeneous equation over the two-element field. -/
private lemma f2Vec_dot (a b : Fin T → Bool) :
    (f2Vec a ⬝ᵥ f2Vec b = 0) ↔ dotOdd a b = false := by
  have hd : f2Vec a ⬝ᵥ f2Vec b = (dotNat a b : ZMod 2) := by
    unfold dotProduct dotNat
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases ha : a i <;> cases hb : b i <;> simp [f2Vec, ha, hb]
  rw [hd, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one (dotNat a b) with h | h <;> simp [dotOdd,h]

private lemma f2_rank (s : Fin T → Bool) (hs : s ≠ zeroStr T)
    (x : Fin n → Fin T → Bool)
    (h : ∀ r : Fin T → Bool, (∀ j, dotOdd (x j) r = false) ↔ r = zeroStr T ∨ r = s) :
    finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (fun j => f2Vec (x j)))) = T - 1 := by
  let M := Matrix.of (fun j => f2Vec (x j))
  have hk (r : Fin T → Bool) :
      f2Vec r ∈ LinearMap.ker M.mulVecLin ↔ r = zeroStr T ∨ r = s := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, ← h r]
    exact forall_congr' fun j => f2Vec_dot (x j) r
  have hker : LinearMap.ker M.mulVecLin = Submodule.span (ZMod 2) {f2Vec s} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨r, rfl⟩ := f2Vec_surj v
      rcases (hk r).mp hv with rfl | rfl
      · have h0 : f2Vec (zeroStr T) = 0 := by ext i; simp [f2Vec, zeroStr]
        rw [h0]
        exact Submodule.zero_mem _
      · exact Submodule.mem_span_singleton_self _
    · rw [Submodule.span_singleton_le_iff_mem, hk]
      exact Or.inr rfl
  have hr := M.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_span_singleton (f2Vec_ne_zero s hs), finrank_pi, Fintype.card_fin] at hr
  have hM : M.rank + 1 = T := hr
  exact M.rank_eq_finrank_span_row.symm.trans (show M.rank = T - 1 by omega)

/-- Table II recovers the hidden string as soon as the only parities vanishing
on all observed rows are the zero parity and the hidden parity. This condition
also covers the all-zero secret, for which no nonzero candidate exists. -/
theorem rank_decoder {T n : ℕ} (_hT : 1 ≤ T) (s : Fin T → Bool) (x : Fin n → Fin T → Bool)
    (h : ∀ r : Fin T → Bool, (∀ j, dotOdd (x j) r = false) ↔ r = zeroStr T ∨ r = s) :
    decTableII T n (List.ofFn ((blocksEquiv n T).symm x)) = s := by
  let bs := List.ofFn ((blocksEquiv n T).symm x)
  have hb (j : Fin n) : blockBits T bs j = x j := by
    simp only [bs, blockBits_ofFn, Equiv.apply_symm_apply]
  have hc (r : Fin T → Bool) (hr : r ≠ zeroStr T)
      (hv : ∀ j : Fin n, dotOdd (blockBits T bs j) r = false) : r = s :=
    ((h r).mp (by simpa only [hb] using hv)).resolve_left hr
  change decTableII T n bs = s
  unfold decTableII
  by_cases hs : s = zeroStr T
  · split
    · split
      · rename_i he
        exact hc _ (Classical.choose_spec he).1 (Classical.choose_spec he).2
      · exact hs.symm
    · exact hs.symm
  · have hrows : rowsF2 T n bs = fun j => f2Vec (x j) := by
      funext j i
      simp only [rowsF2, hb, f2Vec]
    have hsol : ∃ r : Fin T → Bool, r ≠ zeroStr T ∧
        ∀ j : Fin n, dotOdd (blockBits T bs j) r = false :=
      ⟨s, hs, fun j => by rw [hb]; exact (h s).mpr (Or.inr rfl) j⟩
    rw [hrows, if_pos (f2_rank s hs x h), dif_pos hsol]
    exact hc _ (Classical.choose_spec hsol).1 (Classical.choose_spec hsol).2

end SqueezeSense
end

-- RankBound
section
namespace SqueezeSense

private lemma prob_all_even {n T : ℕ} (P : (Fin T → Bool) → ℝ) (r : Fin T → Bool) :
    (∑ x : Fin n → Fin T → Bool,
        if ∀ j, dotOdd (x j) r = false then ∏ j, P (x j) else 0) =
      (∑ a, if dotOdd a r = false then P a else 0) ^ n := by
  have eq := Fintype.prod_sum (κ := fun _ : Fin n => Fin T → Bool)
    (fun _ a => if dotOdd a r = false then P a else 0)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_ite_zero] at eq
  rw [eq]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> rfl

/-- A true parity check can fail on any of n rows. Every other nonzero
candidate has probability exactly 2⁻ⁿ of passing all the checks. -/
theorem rank_success {T n : ℕ} (hT : 1 ≤ T) (ε : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (s : Fin T → Bool) :
    1 - ((n:ℝ) * T * ε + (2:ℝ)^T * (1/2 : ℝ)^n) ≤
      ∑ x : Fin n → Fin T → Bool,
        if decTableII T n (List.ofFn ((blocksEquiv n T).symm x)) = s
        then ∏ j, noisyBlockLaw ε (parityPMF T s) (x j) else 0 := by
  classical
  let P := noisyBlockLaw ε (parityPMF T s)
  let W (x : Fin n → Fin T → Bool) := ∏ j, P (x j)
  let A (r : Fin T → Bool) (x : Fin n → Fin T → Bool) := ∀ j, dotOdd (x j) r = false
  let B (r : Fin T → Bool) (x : Fin n → Fin T → Bool) :=
    if r ≠ zeroStr T ∧ r ≠ s then (if A r x then W x else 0) else 0
  let D (x : Fin n → Fin T → Bool) := decTableII T n (List.ofFn ((blocksEquiv n T).symm x))
  have hw (x) : 0 ≤ W x := Finset.prod_nonneg fun _ _ =>
    noisyBlockLaw_nonneg _ hε (by linarith) _ _
  have hB (x) (r) (_ : r ∈ Finset.univ) : 0 ≤ B r x := by
    unfold B
    split_ifs <;> first | exact le_rfl | exact hw x
  have hz (a : Fin T → Bool) : dotOdd a (zeroStr T) = false := by
    simp [dotOdd, dotNat, zeroStr]
  have cover (x) : (if A s x then W x else 0) ≤
      (if D x = s then W x else 0) + ∑ r, B r x := by
    by_cases hs : A s x
    · rw [if_pos hs]
      by_cases hd : D x = s
      · rw [if_pos hd]
        exact le_add_of_nonneg_right (Finset.sum_nonneg (hB x))
      rw [if_neg hd, zero_add]
      have hex : ∃ r, (r ≠ zeroStr T ∧ r ≠ s) ∧ A r x := by
        by_contra hc
        apply hd
        apply rank_decoder hT s x
        intro r
        constructor
        · intro hr
          by_contra hn
          exact hc ⟨r, not_or.mp hn, hr⟩
        · rintro (rfl | rfl)
          · exact fun j => hz _
          · exact hs
      obtain ⟨r,hr,ha⟩ := hex
      simpa only [B, if_pos hr, if_pos ha] using
        (Finset.single_le_sum (hB x) (Finset.mem_univ r))
    · rw [if_neg hs]
      exact add_nonneg (by split <;> first | exact hw x | exact le_rfl) (Finset.sum_nonneg (hB x))
  have hsp (r) : (∑ x, B r x) ≤ (1/2 : ℝ) ^ n := by
    by_cases hr : r ≠ zeroStr T ∧ r ≠ s
    · simp only [B, if_pos hr, A, W]
      unfold P
      rw [prob_all_even, parity_mean _ hε he s r hr.1, if_neg hr.2, add_zero]
    · simp only [B, if_neg hr, Finset.sum_const_zero]
      positivity
  have hfail := Finset.sum_le_sum (s := Finset.univ) fun r _ => hsp r
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat] at hfail
  have htrue : 1 - (n:ℝ) * T * ε ≤ ∑ x, if A s x then W x else 0 := by
    change _ ≤ ∑ x : Fin n → Fin T → Bool,
      if ∀ j, dotOdd (x j) s = false then ∏ j, P (x j) else 0
    rw [prob_all_even]
    by_cases hs : s = zeroStr T
    · subst s
      simp only [hz, if_true, P, noisyBlockLaw_sum, one_pow]
      exact sub_le_self _ (by positivity)
    unfold P
    rw [parity_mean _ hε he s s hs, if_pos rfl]
    have hh : (SqueezeSense.hw s : ℝ) ≤ T := by
      exact_mod_cast (show SqueezeSense.hw s ≤ T by
        simpa [SqueezeSense.hw] using Finset.card_filter_le Finset.univ (fun i => s i = true))
    have hh1 := one_add_mul_sub_le_pow (show -1 ≤ 1 - 2 * ε by linarith) (SqueezeSense.hw s)
    have hh2 : 1 - T * ε ≤ 1 / 2 + (1 - 2 * ε) ^ SqueezeSense.hw s / 2 := by
      linarith [mul_le_mul_of_nonneg_right hh hε]
    refine le_trans ?_ (one_add_mul_sub_le_pow (show -1 ≤ 1 / 2 +
      (1 - 2 * ε) ^ SqueezeSense.hw s / 2 by
        have hh3 := pow_nonneg (by linarith : 0 ≤ 1-2*ε) (SqueezeSense.hw s)
        linarith) n)
    linarith [mul_le_mul_of_nonneg_left hh2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hc := Finset.sum_le_sum (s := Finset.univ) fun x _ => cover x
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun x r => B r x)] at hc
  change _ ≤ ∑ x, if D x = s then W x else 0
  linarith only [hc, htrue, hfail]
end SqueezeSense
end

-- UpperII
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

private lemma tableII_error {T : ℕ} (hT : 1 ≤ T) {ε : ℝ}
    (he : ε ≤ 1 / (200 * (T : ℝ)^2)) :
    (2/3 : ℝ) ≤ 1 - (((25*T : ℕ) : ℝ) * T * ε + (2:ℝ)^T * (1/2 : ℝ)^(25*T)) := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have ha : ((25*T : ℕ) : ℝ) * T * ε ≤ 1 / 8 := by
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ((25*T : ℕ) : ℝ) * T)).trans ?_
    push_cast
    exact le_of_eq (by field_simp; ring)
  have hb : (2:ℝ)^T * (1/2 : ℝ)^(25*T) ≤ 1 / 8 := by
    rw [pow_mul, ← mul_pow]
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hT).trans ?_
    norm_num
  linarith

theorem tableII_statistical (T : ℕ) (hT : 1 ≤ T) (z : ℝ)
    (hz : 2 * Real.sqrt (2 * Real.log (10 * T)) ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ) :
    IsGaussProtocol z (25 * (T : ℝ) ^ 2) (pulsedSig φ) (tableII T z) ∧
      Solves14 T (pulsedSig φ) (tableII T z) := by
  refine ⟨tableII_protocol T hT z hz φ hφ, ?_⟩
  intro s
  let n := 25*T
  let P := noisyBlockLaw (epsI z) (parityPMF T s)
  obtain ⟨hz', he⟩ := tableII_eps T hT z hz
  have hn : ∀ y, 0 ≤ P y :=
    noisyBlockLaw_nonneg _ (epsI_nonneg z) (by linarith [epsI_half hz']) _
  apply success_of_real (readout_success (n := n) hT (parityLaw T s) _ (tableI_bit_meas z)
    _ hn (tableI_one_block z hz' s) (decTableII T n) (tableII T z) φ
    (tableI_acc hφ z (n*T) (decTableII T n)) s)
  exact (tableII_error hT he).trans (rank_success (n := n) hT _ (epsI_nonneg z) (epsI_half hz') s)
end SqueezeSense
end

-- TMProgram
section
namespace SqueezeSense.Stack

inductive Op
  | right
  | left
  | copy
  | nand
  | drop
  | zero
  | one
  | xor
  | take
  deriving DecidableEq

structure Data where
  main : List Bool
  tmp : List Bool
  out : List Bool

def act : Op → Data → Data
  | .right, ⟨m,t,o⟩ => ⟨m.tail,m.headD false :: t,o⟩
  | .left, ⟨m,t,o⟩ => ⟨t.headD false :: m,t.tail,o⟩
  | .copy, ⟨m,t,o⟩ => ⟨m,t,m.headD false :: o⟩
  | .nand, ⟨m,t,o⟩ => ⟨(!(o.headD false && o.tail.headD false)) :: m,t,o.tail.tail⟩
  | .drop, ⟨m,t,o⟩ => ⟨m.tail,t,o⟩
  | .zero, ⟨m,t,o⟩ => ⟨false :: m,t,o⟩
  | .one, ⟨m,t,o⟩ => ⟨true :: m,t,o⟩
  | .xor, ⟨m,t,o⟩ => ⟨(o.headD false ^^ o.tail.headD false) :: m,t,o.tail.tail⟩
  | .take, ⟨m,t,o⟩ => ⟨o.headD false :: m,t,o.tail⟩

def run (p : List Op) (d : Data) : Data := p.foldl (fun d i => act i d) d

@[simp] theorem run_nil (d : Data) : run [] d = d := rfl
@[simp] theorem run_cons (i : Op) (p : List Op) (d : Data) : run (i :: p) d = run p (act i d) := rfl
theorem run_append (p q : List Op) (d : Data) : run (p ++ q) d = run q (run p d) := by
  simp [run]

end SqueezeSense.Stack
end

-- TMMachine
section
namespace SqueezeSense.Stack
open Turing

/-! A fixed machine interprets a straight-line program supplied as a binary
prefix. It uses four binary stacks, one Boolean register and two labels. The
load phase reverses the code onto the program stack. Thereafter a fixed-depth
decision tree reads a four-bit opcode and executes one instruction per step.
The data suffix is untouched during loading. -/

private abbrev K := Bool × Bool
private abbrev A : K := (false, false)
private abbrev B : K := (false, true)
private abbrev C : K := (true, false)
private abbrev P : K := (true, true)
private abbrev St := TM2.Stmt (fun _ : K => Bool) Bool Bool
private abbrev Config := TM2.Cfg (fun _ : K => Bool) Bool Bool

private def bits : Op → List Bool
  | .right => [false, false, false, false]
  | .left  => [false, false, false, true]
  | .copy  => [false, false, true, false]
  | .nand  => [false, false, true, true]
  | .drop  => [false, true, false, false]
  | .zero  => [false, true, false, true]
  | .one   => [false, true, true, false]
  | .xor   => [false, true, true, true]
  | .take  => [true, false, false, false]

private def encode (p : List Op) : List Bool :=
  p.flatMap fun i => true :: (bits i).reverse

def advice (p : List Op) : List Bool := encode p.reverse ++ [false]

private def readBit (_ : Bool) (b : Option Bool) : Bool := b.getD false
private def jump (l : Bool) : St := .load (fun _ => false) (.goto (fun _ => l))
private def move (a b : K) (q : St) : St := .pop a readBit (.push b id q)

private def loadCode : St :=
  .pop A readBit (.branch id (move A P (move A P (move A P (move A P (jump false))))) (jump true))

private def perform : Op → St
  | .right => move A B (jump true)
  | .left  => move B A (jump true)
  | .copy  => .peek A readBit (.push C id (jump true))
  | .nand  => .pop C readBit (.pop C (fun a b => !(a && b.getD false)) (.push A id (jump true)))
  | .drop  => .pop A readBit (jump true)
  | .zero  => .push A (fun _ => false) (jump true)
  | .one   => .push A (fun _ => true) (jump true)
  | .xor   => .pop C readBit (.pop C (fun a b => a ^^ b.getD false) (.push A id (jump true)))
  | .take  => move C A (jump true)

private def branchBit (ifZero ifOne : St) : St :=
  .pop P readBit (.branch id ifOne ifZero)

private def execute : St :=
  .peek P (fun _ v => v.isSome)
    (.branch id
      (branchBit (branchBit
        (branchBit (branchBit (perform .right) (perform .left))
          (branchBit (perform .copy) (perform .nand)))
        (branchBit (branchBit (perform .drop) (perform .zero))
          (branchBit (perform .one) (perform .xor))))
        (branchBit (branchBit (branchBit (perform .take) .halt) .halt) .halt))
      .halt)

def machine : FinTM2 where
  K := K
  k₀ := A
  k₁ := C
  Γ _ := Bool
  Λ := Bool
  main := false
  σ := Bool
  initialState := false
  m l := if l then execute else loadCode

def ein : machine.Γ machine.k₀ ≃ Bool := Equiv.refl Bool
def eout : machine.Γ machine.k₁ ≃ Bool := Equiv.refl Bool

private def stkVal (d : Data) (code : List Bool) : K → List Bool
  | (false, false) => d.main
  | (false, true)  => d.tmp
  | (true, false)  => d.out
  | (true, true)   => code

private def cfg (l : Option Bool) (d : Data) (code : List Bool) : Config :=
  ⟨l, false, stkVal d code⟩

private lemma cfg_eq {l : Option Bool} {d : Data} {code : List Bool}
    {w : K → List Bool} (h : ∀ k, w k = stkVal d code k) :
    some (TM2.Cfg.mk l false w : Config) = some (cfg l d code) := by
  rw [funext h]; rfl

private lemma end_load (m code : List Bool) :
    machine.step (cfg (some false) ⟨false :: m, [], []⟩ code) =
      some (cfg (some true) ⟨m, [], []⟩ code) := by
  apply cfg_eq
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl

private lemma load_op (i : Op) (m code : List Bool) :
    machine.step (cfg (some false) ⟨true :: ((bits i).reverse ++ m), [], []⟩ code) =
      some (cfg (some false) ⟨m, [], []⟩ (bits i ++ code)) := by
  cases i <;> apply cfg_eq <;> rintro ⟨a,b⟩ <;> cases a <;> cases b <;> rfl

private lemma run_op (i : Op) (d : Data) (code : List Bool) :
    machine.step (cfg (some true) d (bits i ++ code)) =
      some (cfg (some true) (act i d) code) := by
  rcases d with ⟨m,t,o⟩
  cases i <;> apply cfg_eq <;> rintro ⟨a,b⟩ <;> cases a <;> cases b <;> try rfl
  all_goals cases m <;> cases t <;> cases o <;> try rfl
  all_goals rename_i _ os; cases os <;> rfl

private lemma end_run (d : Data) :
    machine.step (cfg (some true) d []) = some (cfg none d []) := by
  rfl

private def next : Option Config → Option Config := fun x => x.bind machine.step

private lemma load_many (p : List Op) (m code : List Bool) :
    next^[p.length + 1] (some (cfg (some false) ⟨encode p ++ false :: m, [], []⟩ code)) =
      some (cfg (some true) ⟨m, [], []⟩ (p.reverse.flatMap bits ++ code)) := by
  induction p generalizing code with
  | nil =>
    exact end_load m code
  | cons i p ih =>
    have he : encode (i :: p) ++ false :: m =
        true :: ((bits i).reverse ++ (encode p ++ false :: m)) := by
      simp [encode]
    rw [he, List.length_cons, Function.iterate_succ_apply,
        show next (some (cfg (some false)
          ⟨true :: ((bits i).reverse ++ (encode p ++ false :: m)), [], []⟩ code)) = _
          from load_op i (encode p ++ false :: m) code, ih]
    simp [List.reverse_cons]

private lemma run_many (p : List Op) (d : Data) :
    next^[p.length + 1] (some (cfg (some true) d (p.flatMap bits))) =
      some (cfg none (run p d) []) := by
  induction p generalizing d with
  | nil => exact end_run d
  | cons i p ih =>
    rw [List.length_cons, List.flatMap_cons, Function.iterate_succ_apply,
      show next (some (cfg (some true) d (bits i ++ p.flatMap bits))) = _
        from run_op i d (p.flatMap bits), ih]
    rfl

private lemma start_cfg (m : List Bool) :
    initList machine (m.map ein.symm) = cfg (some false) ⟨m, [], []⟩ [] := by
  rw [show m.map ein.symm = m from List.map_id m]
  unfold initList cfg
  congr 1
  funext k
  rcases k with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private lemma halt_cfg (o : List Bool) :
    haltList machine (o.map eout.symm) = cfg none ⟨[], [], o⟩ [] := by
  rw [show o.map eout.symm = o from List.map_id o]
  unfold haltList cfg
  congr 1
  funext k
  rcases k with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- The advice contains exactly five bits per instruction and one terminator. -/
theorem advice_length (p : List Op) : (advice p).length = 5 * p.length + 1 := by
  have h (q : List Op) : (encode q).length = 5 * q.length := by
    induction q with
    | nil => rfl
    | cons i q ih =>
      have hl : (bits i).length = 4 := by cases i <;> rfl
      have he : encode (i :: q) = true :: ((bits i).reverse ++ encode q) := rfl
      rw [he, List.length_cons, List.length_append, List.length_reverse, hl, ih, List.length_cons]
      omega
  simp [advice, h]

/-- The same finite machine works for every program and input. Loading and
execution each take one step per instruction plus one terminal step. -/
theorem tm_correct (p : List Op) (bs out : List Bool)
    (h : run p ⟨bs, [], []⟩ = ⟨[], [], out⟩) :
    TMOutputsWithin machine ein eout (advice p ++ bs) out (2 * p.length + 2) := by
  refine ⟨⟨⟨2 * p.length + 2, ?_⟩, le_rfl⟩⟩
  change next^[2 * p.length + 2] (some (initList machine ((advice p ++ bs).map ein.symm))) =
    some (haltList machine (out.map eout.symm))
  rw [start_cfg, halt_cfg, advice, List.append_assoc, List.singleton_append,
    show 2 * p.length + 2 = p.length + 1 + (p.reverse.length + 1) by
      rw [List.length_reverse]; omega,
    Function.iterate_add_apply, load_many, List.reverse_reverse, List.append_nil, run_many, h]
  rfl

end SqueezeSense.Stack
end

-- TMTime
section
namespace SqueezeSense

/-- A polynomial-size straight-line decoder supplies an allowed advice prefix
for the fixed stack machine. The total includes sensing time, the threshold
tests, loading of every instruction and execution of every instruction. -/
theorem tableII_of_programs (C k : ℕ)
    (h : ∀ T : ℕ, 1 ≤ T → ∃ p : List Stack.Op, p.length ≤ C * T ^ k ∧
      ∀ b : List Bool, b.length = 25 * T * T →
        Stack.run p ⟨b, [], []⟩ = ⟨[], [], List.ofFn (decTableII T (25 * T) b)⟩) :
    ∃ (k : ℕ) (C : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
      ∀ T : ℕ, 1 ≤ T → ∃ adv : List Bool,
        CompTimeLe (ι := Unit) (25 * (T : ℝ) ^ 2) (25 * T * T) (fun _ bs => adv ++ bs)
          (fun _ bs => List.ofFn (decTableII T (25 * T) bs)) tm ein eout (C * (T : ℝ) ^ k) := by
  refine ⟨max 2 k, 52 + 2 * C, Stack.machine, Stack.ein, Stack.eout, ?_⟩
  intro T hT
  obtain ⟨p, hlen, hout⟩ := h T hT
  refine ⟨Stack.advice p, 2 * p.length + 2,
    fun _ bs hb => Stack.tm_correct p bs _ (hout bs hb), ?_⟩
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h0 : (1 : ℝ) ≤ (T : ℝ) ^ max 2 k := one_le_pow₀ ht
  have h2 : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ max 2 k := pow_le_pow_right₀ ht (le_max_left _ _)
  have hk : (T : ℝ) ^ k ≤ (T : ℝ) ^ max 2 k := pow_le_pow_right₀ ht (le_max_right _ _)
  have hlen' : (p.length : ℝ) ≤ C * (T : ℝ) ^ k := by exact_mod_cast hlen
  push_cast
  linarith only [h0, h2, hlen', mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg C)]

end SqueezeSense
end

-- ProjectionBase
section
namespace SqueezeSense

abbrev ProjCols (T : ℕ) := Fin T → Fin T → ZMod 2

def projInit (T : ℕ) : ProjCols T := fun i k => if i = k then 1 else 0

variable {T : ℕ}

def projPiv (a : Fin T → ZMod 2) (P : ProjCols T) (i : Fin T) : Prop :=
  a ⬝ᵥ P i ≠ 0 ∧ ∀ j < i, a ⬝ᵥ P j = 0

open scoped Classical in
noncomputable def projStep (P : ProjCols T) (a : Fin T → ZMod 2) : ProjCols T :=
  fun j => if h : ∃ i, projPiv a P i then P j + (a ⬝ᵥ P j) • P (Classical.choose h) else P j

def projUnique (P : ProjCols T) : Prop :=
  ∀ i j, P i ≠ 0 → P j ≠ 0 → P i = P j

open scoped Classical in
noncomputable def projOut (P : ProjCols T) (k : Fin T) : Bool :=
  decide (projUnique P ∧ ∃ i, P i k = 1)

noncomputable def projRun (T n : ℕ) (bs : List Bool) : ProjCols T :=
  (List.ofFn (rowsF2 T n bs)).foldl projStep (projInit T)

theorem projPiv_unique {P : ProjCols T} {a : Fin T → ZMod 2} {i j : Fin T}
    (hi : projPiv a P i) (hj : projPiv a P j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (hi.1 (hj.2 i h)).elim
  · exact h
  · exact (hj.1 (hi.2 j h)).elim

open scoped Classical in
theorem projStep_bit (P : ProjCols T) (a : Fin T → ZMod 2) (j k : Fin T) :
    projStep P a j k =
      P j k + (a ⬝ᵥ P j) * (if ∃ i, projPiv a P i ∧ P i k = 1 then 1 else 0) := by
  unfold projStep
  split
  · rename_i h
    have he : (∃ i, projPiv a P i ∧ P i k = 1) ↔ P (Classical.choose h) k = 1 := by
      constructor
      · rintro ⟨i,hi,hi'⟩
        rw [projPiv_unique (Classical.choose_spec h) hi]
        exact hi'
      · exact fun hv => ⟨_,Classical.choose_spec h,hv⟩
    have hh : ∀ u : ZMod 2, (if u = 1 then 1 else 0) = u := by decide
    simp only [he, hh, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rename_i h
    have hn : ¬∃ i, projPiv a P i ∧ P i k = 1 := by
      rintro ⟨i,hi,_⟩
      exact h ⟨i,hi⟩
    simp [hn]

end SqueezeSense
end

-- LayerBase
section
namespace SqueezeSense

/-- The columns of the projection follow the original outcome bits. -/
def projBits {T : ℕ} (P : ProjCols T) : List Bool :=
  List.ofFn fun i : Fin (T * T) =>
    decide (P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = 1)

@[simp] theorem projBits_length {T : ℕ} (P : ProjCols T) : (projBits P).length = T * T :=
  List.length_ofFn

theorem projBits_get {T : ℕ} (bs : List Bool) (P : ProjCols T) (i k : Fin T) :
    (bs ++ projBits P).getD (bs.length + (finProdFinEquiv (i,k)).val) false =
      decide (P i k = 1) := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    projBits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos (finProdFinEquiv (i,k)).isLt]
  simp only [Fin.eta, Equiv.symm_apply_apply, Option.getD_some]

end SqueezeSense
end

-- Formula
section
namespace SqueezeSense

/-- Formula leaves are addressed by an input index. Counting each occurrence
ensures that the bound also covers evaluation without sharing subformulas. -/
inductive Formula (ι : Type)
  | var (i : ι)
  | const (b : Bool)
  | nand (x y : Formula ι)
  | xor (x y : Formula ι)

namespace Formula

variable {ι κ : Type}

def eval (x : Formula ι) (σ : ι → Bool) : Bool :=
  match x with
  | .var i => σ i
  | .const b => b
  | .nand a b => !(a.eval σ && b.eval σ)
  | .xor a b => a.eval σ ^^ b.eval σ

def size : Formula ι → ℕ
  | .var _ | .const _ => 1
  | .nand x y | .xor x y => x.size + y.size + 1

def not (x : Formula ι) : Formula ι := nand x (.const true)
def and (x y : Formula ι) : Formula ι := (nand x y).not
def or (x y : Formula ι) : Formula ι := nand x.not y.not

@[simp] theorem size_var (i : ι) : (var i).size = 1 := rfl
@[simp] theorem size_const (b : Bool) : (const b : Formula ι).size = 1 := rfl
@[simp] theorem size_nand (x y : Formula ι) : (nand x y).size = x.size + y.size + 1 := rfl
@[simp] theorem size_xor (x y : Formula ι) : (xor x y).size = x.size + y.size + 1 := rfl
@[simp] theorem size_not (x : Formula ι) : x.not.size = x.size + 2 := rfl
@[simp] theorem size_and (x y : Formula ι) : (and x y).size = x.size + y.size + 3 := rfl
@[simp] theorem size_or (x y : Formula ι) : (or x y).size = x.size + y.size + 5 := by
  rw [or, size_nand, size_not, size_not]
  omega

@[simp] theorem eval_var (i : ι) (σ : ι → Bool) : (var i).eval σ = σ i := rfl
@[simp] theorem eval_const (b : Bool) (σ : ι → Bool) : (const b).eval σ = b := rfl
@[simp] theorem eval_nand (x y : Formula ι) (σ : ι → Bool) :
    (nand x y).eval σ = (!(x.eval σ && y.eval σ)) := rfl
@[simp] theorem eval_xor (x y : Formula ι) (σ : ι → Bool) :
    (xor x y).eval σ = (x.eval σ ^^ y.eval σ) := rfl
@[simp] theorem eval_not (x : Formula ι) (σ : ι → Bool) :
    x.not.eval σ = (!x.eval σ) := by simp [not]
@[simp] theorem eval_and (x y : Formula ι) (σ : ι → Bool) :
    (and x y).eval σ = (x.eval σ && y.eval σ) := by simp [and]
@[simp] theorem eval_or (x y : Formula ι) (σ : ι → Bool) :
    (or x y).eval σ = (x.eval σ || y.eval σ) := by
  rw [or, eval_nand, eval_not, eval_not]
  cases x.eval σ <;> cases y.eval σ <;> rfl

private theorem fold_size (f : κ → Formula ι) (s : ℕ) (h : ∀ i, (f i).size ≤ s)
    (op : Formula ι → Formula ι → Formula ι) (k : ℕ)
    (hop : ∀ x y, (op x y).size = x.size + y.size + k)
    (b : Bool) (l : List κ) :
    (l.foldr (fun i acc => op (f i) acc) (.const b)).size ≤ 1 + l.length * (s + k) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, hop, List.length_cons, Nat.add_mul, one_mul]
    have := h i
    omega

variable [Fintype κ]

noncomputable def bigOr (f : κ → Formula ι) : Formula ι :=
  Finset.univ.toList.foldr (fun i acc => or (f i) acc) (.const false)
noncomputable def bigAnd (f : κ → Formula ι) : Formula ι :=
  Finset.univ.toList.foldr (fun i acc => and (f i) acc) (.const true)
noncomputable def bigXor (f : κ → Formula ι) : Formula ι :=
  Finset.univ.toList.foldr (fun i acc => xor (f i) acc) (.const false)

theorem size_bigOr (f : κ → Formula ι) (s : ℕ) (h : ∀ i, (f i).size ≤ s) :
    (bigOr f).size ≤ 1 + Fintype.card κ * (s + 5) := by
  simpa only [bigOr, Finset.length_toList, Finset.card_univ] using
    fold_size f s h or 5 size_or false Finset.univ.toList

theorem size_bigAnd (f : κ → Formula ι) (s : ℕ) (h : ∀ i, (f i).size ≤ s) :
    (bigAnd f).size ≤ 1 + Fintype.card κ * (s + 3) := by
  simpa only [bigAnd, Finset.length_toList, Finset.card_univ] using
    fold_size f s h and 3 size_and true Finset.univ.toList

theorem size_bigXor (f : κ → Formula ι) (s : ℕ) (h : ∀ i, (f i).size ≤ s) :
    (bigXor f).size ≤ 1 + Fintype.card κ * (s + 1) := by
  simpa only [bigXor, Finset.length_toList, Finset.card_univ] using
    fold_size f s h xor 1 size_xor false Finset.univ.toList

@[simp] theorem eval_bigOr (f : κ → Formula ι) (σ : ι → Bool) :
    (bigOr f).eval σ = true ↔ ∃ i, (f i).eval σ = true := by
  have e (l : List κ) : (l.foldr (fun i acc => or (f i) acc) (.const false)).eval σ = true ↔
      ∃ i ∈ l, (f i).eval σ = true := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  simpa [bigOr] using e Finset.univ.toList

@[simp] theorem eval_bigAnd (f : κ → Formula ι) (σ : ι → Bool) :
    (bigAnd f).eval σ = true ↔ ∀ i, (f i).eval σ = true := by
  have e (l : List κ) : (l.foldr (fun i acc => and (f i) acc) (.const true)).eval σ = true ↔
      ∀ i ∈ l, (f i).eval σ = true := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih]
  simpa [bigAnd] using e Finset.univ.toList

private theorem xor_zmod (a b : Bool) :
    (if a ^^ b then 1 else 0 : ZMod 2) =
      (if a then 1 else 0 : ZMod 2) + (if b then 1 else 0 : ZMod 2) := by
  cases a <;> cases b <;> decide

theorem eval_bigXor_zmod (f : κ → Formula ι) (σ : ι → Bool) :
    (if (bigXor f).eval σ then 1 else 0 : ZMod 2) =
      ∑ i, (if (f i).eval σ then 1 else 0 : ZMod 2) := by
  classical
  let g := fun i => (if (f i).eval σ then 1 else 0 : ZMod 2)
  have e (l : List κ) :
      (if (l.foldr (fun i acc => xor (f i) acc) (.const false)).eval σ then 1 else 0 : ZMod 2) =
      (l.map g).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, eval_xor, xor_zmod, ih, List.map_cons, List.sum_cons]
  unfold bigXor
  rw [e, ← List.sum_toFinset g (Finset.nodup_toList _), Finset.toList_toFinset]

@[simp] theorem eval_bigXor (f : κ → Formula ι) (σ : ι → Bool) :
    (bigXor f).eval σ = true ↔ (∑ i, (if (f i).eval σ then 1 else 0 : ZMod 2)) = 1 := by
  rw [← eval_bigXor_zmod]
  cases (bigXor f).eval σ <;> decide

end Formula
end SqueezeSense
end

-- FormulaStack
section
namespace SqueezeSense.Formula

open Stack

variable {n m : ℕ}

/-- Visit a variable, copy it, and return the input head to its original position. -/
private def visit : ℕ → List Op
  | 0 => [.copy]
  | i + 1 => .right :: (visit i ++ [.left])

private theorem run_visit (l : List Bool) (i : ℕ) (hi : i < l.length) (t o : List Bool) :
    run (visit i) ⟨l, t, o⟩ = ⟨l, t, l[i] :: o⟩ := by
  induction i generalizing l t with
  | zero =>
    cases l with
    | nil => simp at hi
    | cons a l => rfl
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a l =>
      have h : i < l.length := by simpa using hi
      rw [visit, run_cons, run_append]
      change run [.left] (run (visit i) ⟨l, a :: t, o⟩) = _
      rw [ih l h]
      rfl

private theorem length_visit (i : ℕ) : (visit i).length = 2 * i + 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [visit, List.length_cons, List.length_append, List.length_nil, ih]
    omega

/-- Evaluate a formula on the input and push one result onto the output stack.
The right child runs first, leaving the left argument at the top. -/
private def emit : Formula (Fin n) → List Op
  | .var i => visit i
  | .const b => [if b then .one else .zero, .copy, .drop]
  | .nand x y => emit y ++ emit x ++ [.nand, .copy, .drop]
  | .xor x y => emit y ++ emit x ++ [.xor, .copy, .drop]

private theorem run_emit (f : Formula (Fin n)) (σ : Fin n → Bool) (o : List Bool) :
    run (emit f) ⟨List.ofFn σ, [], o⟩ = ⟨List.ofFn σ, [], f.eval σ :: o⟩ := by
  induction f generalizing o with
  | var i =>
    rw [emit, run_visit _ _ (by simp), List.getElem_ofFn]
    rfl
  | const b => cases b <;> rfl
  | nand x y hx hy =>
    rw [emit, run_append, run_append, hy, hx]
    rfl
  | xor x y hx hy =>
    rw [emit, run_append, run_append, hy, hx]
    rfl

private theorem length_emit (f : Formula (Fin n)) :
    (emit f).length ≤ f.size * (2 * n + 3) := by
  induction f with
  | var i =>
    rw [emit, length_visit, size_var, one_mul]
    omega
  | const b =>
    rw [emit, size_const, one_mul]
    simp
  | nand x y hx hy =>
    rw [emit, List.length_append, List.length_append, size_nand, Nat.add_mul, Nat.add_mul, one_mul]
    simp only [List.length_cons, List.length_nil]
    omega
  | xor x y hx hy =>
    rw [emit, List.length_append, List.length_append, size_xor, Nat.add_mul, Nat.add_mul, one_mul]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem run_emit_list (fs : List (Formula (Fin n))) (σ : Fin n → Bool) (o : List Bool) :
    run (fs.flatMap emit) ⟨List.ofFn σ, [], o⟩ =
      ⟨List.ofFn σ, [], (fs.map fun x => x.eval σ).reverse ++ o⟩ := by
  induction fs generalizing o with
  | nil => rfl
  | cons f fs ih =>
    rw [List.flatMap_cons, run_append, run_emit, ih]
    simp

private theorem length_emit_list (fs : List (Formula (Fin n))) (s : ℕ)
    (hs : ∀ f ∈ fs, f.size ≤ s) :
    (fs.flatMap emit).length ≤ fs.length * (s * (2 * n + 3)) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun g hg => hs g (List.mem_cons_of_mem _ hg)))
      ((length_emit f).trans (Nat.mul_le_mul_right _ (hs _ List.mem_cons_self)))

private theorem run_drop_list (l o : List Bool) :
    run (List.replicate l.length .drop) ⟨l, [], o⟩ = ⟨[], [], o⟩ := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, List.replicate_succ, run_cons]
    exact ih

private theorem run_take_list (l o : List Bool) :
    run (List.replicate o.length .take) ⟨l, [], o⟩ = ⟨o.reverse ++ l, [], []⟩ := by
  induction o generalizing l with
  | nil => rfl
  | cons b o ih =>
    rw [List.length_cons, List.replicate_succ, run_cons]
    change run (List.replicate o.length .take) ⟨b :: l, [], o⟩ = _
    rw [ih]
    simp

/-- Evaluate every output on the unchanged input, erase the input, and
transfer the reversed output stack back to the main stack. -/
def layer (f : Fin m → Formula (Fin n)) : List Op :=
  (List.ofFn f).flatMap emit ++ List.replicate n .drop ++ List.replicate m .take

theorem run_layer (f : Fin m → Formula (Fin n)) (σ : Fin n → Bool) :
    run (layer f) ⟨List.ofFn σ, [], []⟩ = ⟨List.ofFn (fun i => (f i).eval σ), [], []⟩ := by
  rw [layer, run_append, run_append, run_emit_list, List.map_ofFn, List.append_nil]
  let ys := List.ofFn (fun i => (f i).eval σ)
  have hd : run (List.replicate n .drop) ⟨List.ofFn σ, [], ys.reverse⟩ = ⟨[], [], ys.reverse⟩ := by
    simpa only [List.length_ofFn] using run_drop_list (List.ofFn σ) ys.reverse
  change run (List.replicate m .take) (run (List.replicate n .drop) ⟨List.ofFn σ, [], ys.reverse⟩) =
    ⟨ys, [], []⟩
  rw [hd]
  simpa only [ys, List.length_reverse, List.length_ofFn, List.reverse_reverse, List.append_nil]
    using run_take_list [] ys.reverse

theorem length_layer (f : Fin m → Formula (Fin n)) (s : ℕ) (h : ∀ i, (f i).size ≤ s) :
    (layer f).length ≤ m * (s * (2 * n + 3) + 2) + n := by
  have he := length_emit_list (List.ofFn f) s (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact h i)
  rw [List.length_ofFn] at he
  rw [layer, List.length_append, List.length_append, List.length_replicate,
    List.length_replicate, Nat.mul_add m]
  omega

/-- The last layer emits in reverse order, so its result already lies in
the machine's designated output stack in increasing index order. -/
def finalLayer (f : Fin m → Formula (Fin n)) : List Op :=
  (List.ofFn f).reverse.flatMap emit ++ List.replicate n .drop

theorem run_finalLayer (f : Fin m → Formula (Fin n)) (σ : Fin n → Bool) :
    run (finalLayer f) ⟨List.ofFn σ, [], []⟩ = ⟨[], [], List.ofFn (fun i => (f i).eval σ)⟩ := by
  rw [finalLayer, run_append, run_emit_list, List.map_reverse, List.reverse_reverse,
    List.map_ofFn, List.append_nil]
  simpa only [List.length_ofFn, Function.comp_def]
    using run_drop_list (List.ofFn σ) (List.ofFn (fun i => (f i).eval σ))

theorem length_finalLayer (f : Fin m → Formula (Fin n)) (s : ℕ) (h : ∀ i, (f i).size ≤ s) :
    (finalLayer f).length ≤ m * (s * (2 * n + 3) + 2) + n := by
  have he := length_emit_list (List.ofFn f).reverse s (by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hx)
    exact h i)
  rw [List.length_reverse, List.length_ofFn] at he
  rw [finalLayer, List.length_append, List.length_replicate, Nat.mul_add m]
  omega

end SqueezeSense.Formula
end

-- InitialLayer
section
namespace SqueezeSense

open Stack

/-- Prepend a fixed bit vector to the main stack. The program itself contains
only the projection's initial matrix, independent of any observations. -/
private def putBits : List Bool → List Op
  | [] => []
  | b :: l => putBits l ++ [if b then .one else .zero]

private theorem length_putBits (l : List Bool) : (putBits l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [putBits, ih]

private theorem run_putBits (l t : List Bool) : run (putBits l) ⟨[],t,[]⟩ = ⟨l,t,[]⟩ := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [putBits, run_append, ih]
    cases b <;> rfl

private theorem run_initial_aux (bs t l : List Bool) :
    run (List.replicate bs.length .right ++ putBits l ++ List.replicate bs.length .left)
      ⟨bs,t,[]⟩ = ⟨bs ++ l,t,[]⟩ := by
  induction bs generalizing t with
  | nil => simpa using run_putBits l t
  | cons b bs ih =>
    rw [List.length_cons, List.replicate_succ, List.replicate_succ', List.cons_append,
      List.cons_append, run_cons, ← List.append_assoc, run_append]
    change run [.left] (run _ ⟨bs, b :: t, []⟩) = _
    rw [ih]
    rfl

/-- Park the input on the temporary stack while loading the identity matrix. -/
def initialLayer (T n : ℕ) : List Op :=
  List.replicate (n * T) .right ++ putBits (projBits (projInit T)) ++ List.replicate (n * T) .left

theorem run_initialLayer (T n : ℕ) (bs : List Bool) (h : bs.length = n * T) :
    run (initialLayer T n) ⟨bs, [], []⟩ = ⟨bs ++ projBits (projInit T), [], []⟩ := by
  rw [initialLayer, ← h]
  exact run_initial_aux _ _ _

theorem length_initialLayer_exact (T n : ℕ) :
    (initialLayer T n).length = 2 * n * T + T * T := by
  simp only [initialLayer, List.length_append, List.length_replicate, length_putBits, projBits_length]
  ring

theorem length_initialLayer (T : ℕ) (hT : 1 ≤ T) :
    (initialLayer T (25*T)).length ≤ 1500 * T^4 := by
  rw [length_initialLayer_exact]
  have h : T ^ 2 ≤ T ^ 4 := Nat.pow_le_pow_right hT (by norm_num)
  linarith only [h, Nat.zero_le (T^2)]

end SqueezeSense
end

-- LayerStep
section
namespace SqueezeSense
namespace ProjectionCircuit

variable {T : ℕ} {ι : Type}

noncomputable def dot (a : Fin T → Formula ι) (P : Fin T → Fin T → Formula ι) (j : Fin T) :=
  Formula.bigXor fun k => Formula.and (a k) (P j k)

noncomputable def prev (a : Fin T → Formula ι) (P : Fin T → Fin T → Formula ι) (i : Fin T) :=
  Formula.bigAnd fun j => if j < i then Formula.not (dot a P j) else Formula.const true

noncomputable def chosen (a : Fin T → Formula ι) (P : Fin T → Fin T → Formula ι) (k : Fin T) :=
  Formula.bigOr fun i =>
    Formula.and (Formula.and (dot a P i) (prev a P i)) (P i k)

noncomputable def step (a : Fin T → Formula ι) (P : Fin T → Fin T → Formula ι)
    (j k : Fin T) :=
  Formula.xor (P j k) (Formula.and (dot a P j) (chosen a P k))

variable (a : Fin T → Formula ι) (P : Fin T → Fin T → Formula ι) (σ : ι → Bool)
    (b : Fin T → ZMod 2) (Q : ProjCols T)
    (ha : ∀ k, (a k).eval σ = decide (b k = 1))
    (hp : ∀ i k, (P i k).eval σ = decide (Q i k = 1))

private theorem two_ne_zero : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0 := by decide

include ha hp in
theorem eval_dot (j : Fin T) :
    (dot a P j).eval σ = decide (b ⬝ᵥ Q j = 1) := by
  have hmul : ∀ x y : ZMod 2,
      (if (decide (x = 1) && decide (y = 1)) then (1 : ZMod 2) else 0) = x * y := by decide
  rw [Bool.eq_iff_iff, dot, Formula.eval_bigXor, decide_eq_true_eq, dotProduct]
  simp only [Formula.eval_and, ha, hp, hmul]

include ha hp in
theorem eval_prev (i : Fin T) :
    (prev a P i).eval σ = true ↔ ∀ j < i, b ⬝ᵥ Q j = 0 := by
  rw [prev, Formula.eval_bigAnd]
  apply forall_congr'
  intro j
  by_cases h : j < i
  · simp [h, eval_dot a P σ b Q ha hp, two_ne_zero]
  · simp [h]

include ha hp in
theorem eval_chosen (k : Fin T) :
    (chosen a P k).eval σ = true ↔ ∃ i, projPiv b Q i ∧ Q i k = 1 := by
  rw [chosen, Formula.eval_bigOr]
  apply exists_congr
  intro i
  simp only [Formula.eval_and, Bool.and_eq_true, eval_prev a P σ b Q ha hp,
    eval_dot a P σ b Q ha hp, hp, decide_eq_true_eq, projPiv]
  rw [two_ne_zero (b ⬝ᵥ Q i)]

include ha hp in
theorem eval_step (j k : Fin T) :
    (step a P j k).eval σ = decide (projStep Q b j k = 1) := by
  classical
  have h : ∀ (x y : ZMod 2) (v : Bool),
      (decide (x = 1) ^^ (decide (y = 1) && v)) =
        decide (x + y * (if v then 1 else 0) = 1) := by decide
  rw [step, Formula.eval_xor, Formula.eval_and, hp, eval_dot a P σ b Q ha hp, h,
    projStep_bit]
  simp only [eval_chosen a P σ b Q ha hp]

theorem size_step (j k : Fin T) (hT : 1 ≤ T)
    (hs : ∀ i, (a i).size = 1) (hP : ∀ i k, (P i k).size = 1) :
    (step a P j k).size ≤ 51 * T ^ 3 := by
  have hd (i : Fin T) : (dot a P i).size ≤ 1 + T * (5 + 1) := by
    simpa only [Fintype.card_fin, dot] using Formula.size_bigXor
      (fun k => Formula.and (a k) (P i k)) 5 (fun k => by simp [hs, hP])
  have he (i : Fin T) : (prev a P i).size ≤ 1 + T * (1 + T * (5 + 1) + 2 + 3) := by
    simpa only [Fintype.card_fin, prev] using Formula.size_bigAnd
      (fun j => if j < i then Formula.not (dot a P j) else Formula.const true)
      (1 + T * (5 + 1) + 2) (fun j => by
        split
        · rw [Formula.size_not]
          exact Nat.add_le_add_right (hd j) _
        · rw [Formula.size_const]; omega)
  have hq : (chosen a P k).size ≤ 1 + T * (9 + 12 * T + 6 * T ^ 2 + 5) := by
    simpa only [Fintype.card_fin, chosen] using Formula.size_bigOr
      (fun i => Formula.and (Formula.and (dot a P i) (prev a P i)) (P i k))
      (9 + 12 * T + 6 * T ^ 2) (fun i => by
        simp only [Formula.size_and, hP]
        linarith [hd i, he i])
  simp only [step, Formula.size_xor, Formula.size_and, hP]
  have h1 : T ≤ T^2 := by nlinarith
  have h2 : T^2 ≤ T^3 := by nlinarith
  linarith [hd j]

def row (T n : ℕ) (r : Fin n) (k : Fin T) : Formula (Fin (n*T+T*T)) :=
  .var (Fin.castAdd _ (finProdFinEquiv (r,k)))

def col (T n : ℕ) (i k : Fin T) : Formula (Fin (n*T+T*T)) :=
  .var (Fin.natAdd _ (finProdFinEquiv (i,k)))

end ProjectionCircuit

open ProjectionCircuit in
noncomputable def stepFormula (T n : ℕ) (r : Fin n)
    (i : Fin (n*T+T*T)) : Formula (Fin (n*T+T*T)) :=
  Fin.addCases (motive := fun _ => Formula (Fin (n*T+T*T)))
    (fun v => .var (Fin.castAdd _ v))
    (fun v => step (row T n r) (col T n)
      (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2) i

open ProjectionCircuit in
theorem stepFormula_eval {T n : ℕ} (r : Fin n) (bs : List Bool) (P : ProjCols T)
    (h : bs.length = n*T) :
    (List.ofFn fun i => (stepFormula T n r i).eval (fun j => (bs ++ projBits P).getD j false)) =
      bs ++ projBits (projStep P (rowsF2 T n bs r)) := by
  let σ := fun j : Fin (n*T+T*T) => (bs ++ projBits P).getD j false
  have ha (k : Fin T) : (row T n r k).eval σ = decide (rowsF2 T n bs r k = 1) := by
    have hl : (finProdFinEquiv (r,k)).val < bs.length := h.symm ▸ (finProdFinEquiv (r,k)).isLt
    change (bs ++ projBits P).getD (finProdFinEquiv (r,k)).val false = _
    rw [List.getD_append _ _ _ _ hl, finProdFinEquiv_apply_val, add_comm, mul_comm T]
    change blockBits T bs r k = decide ((if blockBits T bs r k then (1 : ZMod 2) else 0) = 1)
    cases blockBits T bs r k <;> decide
  have hp (i k : Fin T) : (col T n i k).eval σ = decide (P i k = 1) := by
    change (bs ++ projBits P).getD (n*T + (finProdFinEquiv (i,k)).val) false = _
    rw [← h, projBits_get]
  rw [List.ofFn_add]
  congr 1
  · have hv (i : Fin (n*T)) :
        (stepFormula T n r (Fin.castAdd _ i)).eval σ = bs.getD i.val false := by
      rw [stepFormula, Fin.addCases_left, Formula.eval_var]
      exact List.getD_append _ _ _ _ (h.symm ▸ i.isLt)
    change (List.ofFn fun i : Fin (n*T) =>
      (stepFormula T n r (Fin.castAdd _ i)).eval σ) = bs
    simp only [hv]
    rw [← h]
    simpa only [List.getD_eq_getElem _ _ (Fin.isLt _)] using
      (List.ofFn_getElem (xs := bs))
  · unfold projBits
    apply List.ofFn_inj.mpr
    funext v
    rw [stepFormula, Fin.addCases_right]
    exact eval_step _ _ _ _ _ ha hp _ _

open ProjectionCircuit in
theorem stepFormula_size (T n : ℕ) (r : Fin n) (i : Fin (n*T+T*T)) (hT : 1 ≤ T) :
    (stepFormula T n r i).size ≤ 51*T^3 := by
  induction i using Fin.addCases with
  | left j =>
    rw [stepFormula, Fin.addCases_left, Formula.size_var]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hT)
  | right v =>
    rw [stepFormula, Fin.addCases_right]
    exact size_step _ _ _ _ hT (fun _ => rfl) (fun _ _ => rfl)

end SqueezeSense
end

-- LayerRun
section
namespace SqueezeSense

/-- An update retains the raw measurement record. Its suffix contains the
projection matrix for the kernel of all rows processed so far. -/
theorem run_stepLayer {T n : ℕ} (r : Fin n) (bs : List Bool) (P : ProjCols T)
    (h : bs.length = n*T) :
    Stack.run (Formula.layer (stepFormula T n r)) ⟨bs ++ projBits P, [], []⟩ =
      ⟨bs ++ projBits (projStep P (rowsF2 T n bs r)), [], []⟩ := by
  let σ := fun j : Fin (n*T+T*T) => (bs ++ projBits P).getD j false
  have hi : List.ofFn σ = bs ++ projBits P := by
    apply List.ext_getElem
    · simp [h]
    · intro i _ h₂
      rw [List.getElem_ofFn]
      simp [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  have ho : (List.ofFn fun i => (stepFormula T n r i).eval σ) =
      bs ++ projBits (projStep P (rowsF2 T n bs r)) := stepFormula_eval r bs P h
  simpa only [hi, ho] using Formula.run_layer (stepFormula T n r) σ

theorem length_stepLayer (T : ℕ) (hT : 1 ≤ T) (r : Fin (25*T)) :
    (Formula.layer (stepFormula T (25*T) r)).length ≤ 75000 * T^7 := by
  refine (Formula.length_layer (stepFormula T (25*T) r) (51*T^3)
    (fun i => stepFormula_size T _ r i hT)).trans ?_
  have h2 := Nat.pow_le_pow_right hT (by decide : 2 ≤ 7)
  have h5 := Nat.pow_le_pow_right hT (by decide : 5 ≤ 7)
  linarith only [h2, h5, Nat.zero_le (T^7)]

noncomputable def updateLayers (T n : ℕ) (rs : List (Fin n)) : List Stack.Op :=
  rs.flatMap fun r => Formula.layer (stepFormula T n r)

theorem run_updateLayers {T n : ℕ} (bs : List Bool) (h : bs.length = n*T)
    (rs : List (Fin n)) (P : ProjCols T) :
    Stack.run (updateLayers T n rs) ⟨bs ++ projBits P, [], []⟩ =
      ⟨bs ++ projBits ((rs.map (rowsF2 T n bs)).foldl projStep P), [], []⟩ := by
  unfold updateLayers
  induction rs generalizing P with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, Stack.run_append, run_stepLayer r bs P h,
      List.map_cons, List.foldl_cons]
    exact ih _

theorem length_updateLayers (T : ℕ) (hT : 1 ≤ T) (rs : List (Fin (25*T))) :
    (updateLayers T (25*T) rs).length ≤ rs.length * (75000 * T^7) := by
  unfold updateLayers
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul,
      Nat.add_comm (_ * _) (75000 * _)]
    exact Nat.add_le_add (length_stepLayer T hT r) ih

end SqueezeSense
end

-- OutputLayer
section
namespace SqueezeSense

private def outVar (T L : ℕ) (i k : Fin T) : Formula (Fin (L + T * T)) :=
  .var ⟨L + (finProdFinEquiv (i, k)).val,
    Nat.add_lt_add_left (finProdFinEquiv (i, k)).isLt L⟩

private noncomputable def outZero (T L : ℕ) (i : Fin T) : Formula (Fin (L + T * T)) :=
  Formula.bigAnd fun k => (outVar T L i k).not

private noncomputable def outEq (T L : ℕ) (i j : Fin T) : Formula (Fin (L + T * T)) :=
  Formula.bigAnd fun k => ((outVar T L i k).xor (outVar T L j k)).not

private noncomputable def outPair (T L : ℕ) (i j : Fin T) : Formula (Fin (L + T * T)) :=
  ((outZero T L i).or (outZero T L j)).or (outEq T L i j)

/-- The output bit is the union of the column bits, gated by the
condition that all nonzero columns agree. -/
noncomputable def outputFormula (T L : ℕ) (k : Fin T) : Formula (Fin (L + T * T)) :=
  (Formula.bigAnd (fun i => Formula.bigAnd (outPair T L i))).and
    (Formula.bigOr fun i => outVar T L i k)

private theorem output_zero_iff (a : ZMod 2) : (!decide (a = 1)) = true ↔ a = 0 := by
  revert a; decide

private theorem output_eq_iff (a b : ZMod 2) :
    (!(decide (a = 1) ^^ decide (b = 1))) = true ↔ a = b := by
  revert a b; decide

private theorem outUnique_iff {T : ℕ} (P : ProjCols T) :
    (∀ i j, (P i = 0 ∨ P j = 0) ∨ P i = P j) ↔ projUnique P := by
  constructor
  · intro h i j hi hj
    exact (h i j).resolve_left (not_or_intro hi hj)
  · intro h i j
    by_cases hi : P i = 0
    · exact .inl (.inl hi)
    by_cases hj : P j = 0
    · exact .inl (.inr hj)
    exact .inr (h i j hi hj)

theorem outputFormula_eval {T L : ℕ} (k : Fin T) (bs : List Bool) (P : ProjCols T)
    (h : bs.length = L) :
    (outputFormula T L k).eval (fun i => (bs ++ projBits P).getD i false) = projOut P k := by
  subst L
  let σ := fun i : Fin (bs.length + T*T) => (bs ++ projBits P).getD i false
  have hv (i j : Fin T) : (outVar T bs.length i j).eval σ = decide (P i j = 1) := by
    simpa only [outVar, Formula.eval, σ] using projBits_get bs P i j
  have hz (i : Fin T) : (outZero T bs.length i).eval σ = true ↔ P i = 0 := by
    simp only [outZero, Formula.eval_bigAnd, Formula.eval_not, hv, output_zero_iff,
      funext_iff, Pi.zero_apply]
  have he (i j : Fin T) : (outEq T bs.length i j).eval σ = true ↔ P i = P j := by
    simp only [outEq, Formula.eval_bigAnd, Formula.eval_not, Formula.eval_xor, hv,
      output_eq_iff, funext_iff]
  have hp (i j : Fin T) : (outPair T bs.length i j).eval σ = true ↔
      (P i = 0 ∨ P j = 0) ∨ P i = P j := by
    simp only [outPair, Formula.eval_or, Bool.or_eq_true, hz, he]
  change (outputFormula T bs.length k).eval σ = _
  rw [Bool.eq_iff_iff]
  simp only [outputFormula, Formula.eval_and, Bool.and_eq_true, Formula.eval_bigAnd,
    Formula.eval_bigOr, hp, outUnique_iff, hv, projOut, decide_eq_true_eq]

theorem outputFormula_size (T L : ℕ) (k : Fin T) (hT : 1 ≤ T) :
    (outputFormula T L k).size ≤ 51 * T ^ 3 := by
  have hz (i : Fin T) : (outZero T L i).size ≤ 1 + T * (3+3) := by
    simpa only [Fintype.card_fin, outZero] using Formula.size_bigAnd
      (fun k => (outVar T L i k).not) 3 (fun _ => le_rfl)
  have he (i j : Fin T) : (outEq T L i j).size ≤ 1 + T * (5+3) := by
    simpa only [Fintype.card_fin, outEq] using Formula.size_bigAnd
      (fun k => ((outVar T L i k).xor (outVar T L j k)).not) 5 (fun _ => le_rfl)
  have hp (i j : Fin T) : (outPair T L i j).size ≤ 13 + 20*T := by
    simp only [outPair, Formula.size_or]
    linarith [hz i, hz j, he i j]
  have hr (i : Fin T) : (Formula.bigAnd (outPair T L i)).size ≤ 1 + T * (13 + 20*T + 3) := by
    simpa only [Fintype.card_fin] using Formula.size_bigAnd (outPair T L i) (13 + 20*T) (hp i)
  have ha := Formula.size_bigAnd (fun i => Formula.bigAnd (outPair T L i))
    (1 + T * (13 + 20*T + 3)) hr
  have hb := Formula.size_bigOr (fun i => outVar T L i k) 1 (fun _ => le_rfl)
  simp only [Fintype.card_fin] at ha hb
  simp only [outputFormula, Formula.size_and]
  have h1 := Nat.one_le_pow 3 T hT
  have h2 := Nat.le_pow (a := T) (by decide : 0 < 3)
  have h3 := Nat.pow_le_pow_right hT (by decide : 2 ≤ 3)
  linarith

end SqueezeSense
end

-- OutputStack
section
namespace SqueezeSense

theorem run_outputLayer {T L : ℕ} (bs : List Bool) (P : ProjCols T) (h : bs.length = L) :
    Stack.run (Formula.finalLayer (outputFormula T L)) ⟨bs ++ projBits P, [], []⟩ =
      ⟨[], [], List.ofFn (projOut P)⟩ := by
  let σ := fun i : Fin (L + T*T) => (bs ++ projBits P).getD i false
  have hi : List.ofFn σ = bs ++ projBits P := by
    apply List.ext_getElem
    · simp [h]
    · intro i h₁ h₂
      rw [List.getElem_ofFn]
      simp [σ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
  have ho : (fun i => (outputFormula T L i).eval σ) = projOut P :=
    funext fun i => outputFormula_eval i bs P h
  simpa only [hi, ho] using Formula.run_finalLayer (outputFormula T L) σ

theorem length_outputLayer (T : ℕ) (hT : 1 ≤ T) :
    (Formula.finalLayer (outputFormula T (25*T*T))).length ≤ 3000 * T^6 := by
  refine (Formula.length_finalLayer (outputFormula T (25*T*T)) (51*T^3)
    (fun k => outputFormula_size T _ k hT)).trans ?_
  have h1 := Nat.le_pow (a := T) (by decide : 0 < 6)
  have h2 := Nat.pow_le_pow_right hT (by decide : 2 ≤ 6)
  have h4 := Nat.pow_le_pow_right hT (by decide : 4 ≤ 6)
  linarith

end SqueezeSense
end

-- Projection
section
namespace SqueezeSense
open Module
variable {T : ℕ}

private def cSpan (P : ProjCols T) := Submodule.span (ZMod 2) (Set.range P)

private lemma cSpan_mem (P : ProjCols T) (i : Fin T) : P i ∈ cSpan P :=
  Submodule.subset_span (Set.mem_range_self _)

private lemma proj_val (a : ZMod 2) (ha : a ≠ 0) : a = 1 :=
  (by decide : ∀ u : ZMod 2, u ≠ 0 → u = 1) a ha

private lemma exists_pivot {P : ProjCols T} {a : Fin T → ZMod 2} {i : Fin T}
    (hi : a ⬝ᵥ P i ≠ 0) : ∃ j, projPiv a P j := by
  let s := Finset.univ.filter fun j => a ⬝ᵥ P j ≠ 0
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro k hk
  by_contra he
  exact hk.not_ge (s.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))

private lemma step_orthogonal (P : ProjCols T) (a : Fin T → ZMod 2) (i : Fin T) :
    a ⬝ᵥ projStep P a i = 0 := by
  unfold projStep
  split
  · rename_i h
    rw [dotProduct_add, dotProduct_smul, proj_val _ (Classical.choose_spec h).1, smul_eq_mul,
      mul_one]
    exact (by decide : ∀ u : ZMod 2, u + u = 0) _
  · rename_i h
    by_contra hn
    exact h (exists_pivot hn)

private def projLin (a v : Fin T → ZMod 2) :
    (Fin T → ZMod 2) →ₗ[ZMod 2] (Fin T → ZMod 2) where
  toFun x := x + (a ⬝ᵥ x) • v
  map_add' x y := by rw [dotProduct_add, add_smul]; abel
  map_smul' b x := by simp only [dotProduct_smul, RingHom.id_apply, smul_add, smul_assoc]

private lemma cSpan_step (P : ProjCols T) (a x : Fin T → ZMod 2) :
    x ∈ cSpan (projStep P a) ↔ x ∈ cSpan P ∧ a ⬝ᵥ x = 0 := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine ⟨?_, step_orthogonal P a i⟩
      unfold projStep
      split
      · exact (cSpan P).add_mem (cSpan_mem P i) ((cSpan P).smul_mem _ (cSpan_mem P _))
      · exact cSpan_mem P i
    | zero => exact ⟨Submodule.zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      exact ⟨(cSpan P).add_mem hy.1 hz.1, by rw [dotProduct_add, hy.2, hz.2, add_zero]⟩
    | smul b y _ hy =>
      exact ⟨(cSpan P).smul_mem b hy.1, by rw [dotProduct_smul, hy.2, smul_zero]⟩
  · rintro ⟨hx,hax⟩
    by_cases h : ∃ i, projPiv a P i
    · let L := projLin a (P (Classical.choose h))
      have he : projStep P a = L ∘ P := by
        funext i
        rw [projStep, dif_pos h]
        rfl
      unfold cSpan
      rw [he, Set.range_comp, ← Submodule.map_span]
      exact ⟨x,hx, by simp [L, projLin, hax]⟩
    · have he : projStep P a = P := by
        funext i
        rw [projStep, dif_neg h]
      rwa [he]

private lemma cSpan_run (rows : List (Fin T → ZMod 2)) (P : ProjCols T) (x : Fin T → ZMod 2) :
    x ∈ cSpan (rows.foldl projStep P) ↔ x ∈ cSpan P ∧ ∀ a ∈ rows, a ⬝ᵥ x = 0 := by
  induction rows generalizing P with
  | nil => simp
  | cons a rows ih =>
    rw [List.foldl_cons, ih, cSpan_step]
    simp [and_assoc]

theorem proj_span (T n : ℕ) (bs : List Bool) :
    Submodule.span (ZMod 2) (Set.range (projRun T n bs)) =
      LinearMap.ker (Matrix.of (rowsF2 T n bs)).mulVecLin := by
  have hI : projInit T = ⇑(Pi.basisFun (ZMod 2) (Fin T)) := by
    funext i k
    simp [projInit, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have hi : cSpan (projInit T) = ⊤ := by
    rw [hI]
    exact (Pi.basisFun (ZMod 2) (Fin T)).span_eq
  ext x
  change x ∈ cSpan (projRun T n bs) ↔ _
  rw [projRun, cSpan_run, hi, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  simp [List.mem_ofFn, Matrix.mulVec]

private lemma cSpan_exists (P : ProjCols T) (h : finrank (ZMod 2) (cSpan P) = 1) :
    ∃ i, P i ≠ 0 := by
  by_contra! h0
  have hz : cSpan P = ⊥ := by
    apply Submodule.span_eq_bot.mpr
    rintro _ ⟨i,rfl⟩
    exact h0 i
  exact one_ne_zero (h.symm.trans (Submodule.finrank_eq_zero.mpr hz))

private lemma projOut_of_rank_one (P : ProjCols T) (h : finrank (ZMod 2) (cSpan P) = 1)
    (u : Fin T → ZMod 2) (hu : u ∈ cSpan P) (hn : u ≠ 0) :
    projOut P = fun k => decide (u k = 1) := by
  have hspan : Submodule.span (ZMod 2) {u} = cSpan P :=
    Submodule.eq_of_le_of_finrank_le (by rw [Submodule.span_singleton_le_iff_mem]; exact hu)
      (by rw [h, finrank_span_singleton hn])
  have he (i : Fin T) (hi : P i ≠ 0) : P i = u := by
    have hi' := cSpan_mem P i
    rw [← hspan, Submodule.mem_span_singleton] at hi'
    obtain ⟨a,ha⟩ := hi'
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0,zero_smul] at ha
      exact hi ha.symm
    rwa [proj_val a ha0, one_smul, eq_comm] at ha
  have hall : projUnique P := fun i j hi hj => (he i hi).trans (he j hj).symm
  funext k
  have hk : (∃ i, P i k = 1) ↔ u k = 1 := by
    constructor
    · rintro ⟨i,hi⟩
      have hi0 : P i ≠ 0 := by intro h0; simp [h0] at hi
      rwa [he i hi0] at hi
    · obtain ⟨i,hi⟩ := cSpan_exists P h
      exact fun hu' => ⟨i,by rw [he i hi,hu']⟩
  simp [projOut, hall, hk]

private lemma projOut_of_other_rank (P : ProjCols T) (h : finrank (ZMod 2) (cSpan P) ≠ 1) :
    projOut P = zeroStr T := by
  funext k
  have hh : ¬(projUnique P ∧ ∃ i, P i k = 1) := by
    rintro ⟨hall,i,hi⟩
    have hi0 : P i ≠ 0 := by intro h0; simp [h0] at hi
    have he : cSpan P = Submodule.span (ZMod 2) {P i} := by
      refine le_antisymm (Submodule.span_le.mpr ?_)
        (by rw [Submodule.span_singleton_le_iff_mem]; exact cSpan_mem P i)
      rintro _ ⟨j,rfl⟩
      by_cases hj : P j = 0
      · rw [hj]
        exact Submodule.zero_mem _
      · rw [hall j i hj hi0]
        exact Submodule.mem_span_singleton_self _
    exact h (by rw [he, finrank_span_singleton hi0])
  simp [projOut, zeroStr, hh]

private def projectBits (s : Fin T → Bool) : Fin T → ZMod 2 := fun k => if s k then 1 else 0

private lemma projectBits_dot (a b : Fin T → Bool) :
    (projectBits a ⬝ᵥ projectBits b = 0) ↔ dotOdd a b = false := by
  have hd : projectBits a ⬝ᵥ projectBits b = (dotNat a b : ZMod 2) := by
    unfold dotProduct dotNat
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases ha : a i <;> cases hb : b i <;> simp [projectBits, ha, hb]
  rw [hd, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rcases Nat.mod_two_eq_zero_or_one (dotNat a b) with h | h <;> simp [dotOdd,h]

private lemma projectBits_zero (r : Fin T → Bool) : projectBits r = 0 ↔ r = zeroStr T := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  cases h : r i <;> simp [projectBits,zeroStr,h]

private lemma proj_mem_iff (T n : ℕ) (bs : List Bool) (s : Fin T → Bool) :
    projectBits s ∈ cSpan (projRun T n bs) ↔ ∀ j : Fin n, dotOdd (blockBits T bs j) s = false := by
  rw [cSpan, proj_span, LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff]
  exact forall_congr' fun j => projectBits_dot (blockBits T bs j) s

theorem proj_correct (T n : ℕ) (hT : 1 ≤ T) (bs : List Bool) :
    projOut (projRun T n bs) = decTableII T n bs := by
  let M := Matrix.of (rowsF2 T n bs)
  let P := projRun T n bs
  have hr : finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (rowsF2 T n bs))) +
      finrank (ZMod 2) (cSpan P) = T := by
    have hl := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_fin] at hl
    have hm : M.rank + finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = T := hl
    rw [M.rank_eq_finrank_span_row] at hm
    rw [cSpan, proj_span]
    exact hm
  unfold decTableII
  split
  · rename_i h
    have hk : finrank (ZMod 2) (cSpan P) = 1 := by omega
    split
    · rename_i hs
      let s := Classical.choose hs
      have hn : projectBits s ≠ 0 := mt (projectBits_zero s).mp (Classical.choose_spec hs).1
      have hm : projectBits s ∈ cSpan P := (proj_mem_iff T n bs s).mpr (Classical.choose_spec hs).2
      refine (projOut_of_rank_one P hk _ hm hn).trans ?_
      change (fun k => decide (projectBits s k = 1)) = s
      funext k
      cases hsk : s k <;> simp [projectBits,hsk]
    · rename_i hs
      obtain ⟨i,hi⟩ := cSpan_exists P hk
      let s := fun k => decide (P i k = 1)
      have he : projectBits s = P i := by
        funext k
        exact (by decide : ∀ u : ZMod 2, (if decide (u = 1) then 1 else 0) = u) _
      apply False.elim
      refine hs ⟨s,mt (projectBits_zero s).mpr (by rwa [he]),(proj_mem_iff T n bs s).mp ?_⟩
      rw [he]
      exact cSpan_mem P i
  · rename_i h
    exact projOut_of_other_rank P (by omega)

end SqueezeSense
end

-- Iterate
section
namespace SqueezeSense

/-- Append the identity, update the projection once per measured block,
then write the unique nonzero kernel vector, or the all-zero fallback. -/
noncomputable def projectionProgram (T n : ℕ) : List Stack.Op :=
  initialLayer T n ++ updateLayers T n (List.finRange n) ++
    Formula.finalLayer (outputFormula T (n*T))

theorem run_projectionProgram (T n : ℕ) (hT : 1 ≤ T) (bs : List Bool) (h : bs.length = n*T) :
    Stack.run (projectionProgram T n) ⟨bs, [], []⟩ =
      ⟨[], [], List.ofFn (decTableII T n bs)⟩ := by
  rw [projectionProgram, Stack.run_append, Stack.run_append, run_initialLayer T n bs h,
    run_updateLayers bs h, run_outputLayer bs _ h, ← proj_correct T n hT bs]
  simp only [projRun, List.ofFn_eq_map]

theorem length_projectionProgram (T : ℕ) (hT : 1 ≤ T) :
    (projectionProgram T (25*T)).length ≤ 2000000 * T^8 := by
  rw [projectionProgram, List.length_append, List.length_append, length_initialLayer_exact]
  have hm := length_updateLayers T hT (List.finRange (25*T))
  rw [List.length_finRange] at hm
  have h2 := Nat.pow_le_pow_right hT (by decide : 2 ≤ 8)
  have h6 := Nat.pow_le_pow_right hT (by decide : 6 ≤ 8)
  linarith only [hm, h2, h6, length_outputLayer T hT, Nat.zero_le (T^8)]

theorem tableII_programs (T : ℕ) (hT : 1 ≤ T) :
    ∃ p : List Stack.Op, p.length ≤ 2000000 * T ^ 8 ∧
      ∀ b : List Bool, b.length = 25 * T * T →
        Stack.run p ⟨b, [], []⟩ = ⟨[], [], List.ofFn (decTableII T (25*T) b)⟩ :=
  ⟨projectionProgram T (25*T), length_projectionProgram T hT, run_projectionProgram T (25*T) hT⟩

end SqueezeSense
end

-- TMDecoder
section
namespace SqueezeSense

/-- Table II has one fixed finite decoder. Its binary advice depends only on
the pattern length. Sensing, threshold tests and all machine steps are charged. -/
theorem tableII_time :
    ∃ (k : ℕ) (C : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
      ∀ T : ℕ, 1 ≤ T → ∃ adv : List Bool,
        CompTimeLe (ι := Unit) (25 * (T : ℝ) ^ 2) (25 * T * T) (fun _ bs => adv ++ bs)
          (fun _ bs => List.ofFn (decTableII T (25 * T) bs)) tm ein eout (C * (T : ℝ) ^ k) :=
  tableII_of_programs 2000000 8 tableII_programs

end SqueezeSense
end

open MeasureTheory ProbabilityTheory SqueezeSense

theorem solution :
    ∃ (k : ℕ) (C : ℝ) (tm : Turing.FinTM2) (ein : tm.Γ tm.k₀ ≃ Bool) (eout : tm.Γ tm.k₁ ≃ Bool),
      ∀ (T : ℕ), 1 ≤ T → ∀ (z : ℝ), 2 * Real.sqrt (2 * Real.log (10 * T)) ≤ z →
        ∀ (φ : ℝ → ℝ), IsPulseShape φ →
          IsGaussProtocol z (25 * (T : ℝ) ^ 2) (pulsedSig φ) (tableII T z) ∧
            Solves14 T (pulsedSig φ) (tableII T z) ∧
            ∃ adv : List Bool,
              CompTimeLe (ι := Unit) (25 * (T : ℝ) ^ 2) (25 * T * T) (fun _ bs => adv ++ bs)
                (fun _ bs => List.ofFn (decTableII T (25 * T) bs)) tm ein eout (C * (T : ℝ) ^ k) := by
  obtain ⟨k, C, tm, ein, eout, hm⟩ := tableII_time
  refine ⟨k, C, tm, ein, eout, ?_⟩
  intro T hT z hz φ hφ
  exact ⟨(tableII_statistical T hT z hz φ hφ).1, (tableII_statistical T hT z hz φ hφ).2, hm T hT⟩
