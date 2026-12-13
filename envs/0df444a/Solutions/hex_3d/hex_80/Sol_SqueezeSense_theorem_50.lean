-- Prove2me | solution 1 for SqueezeSense.theorem_50
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:16:06.961978+00:00
-- url     : https://prove2.me/submissions/3eb78b96-e1c4-45e3-bd84-e8537f2b21be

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

theorem tableI_protocol (T : ℕ) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ)
    (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool)) :
    IsGaussProtocol z ((T : ℝ) * nTableI T z) (pulsedSig φ) (tableI T z pick) := by
  rw [mul_comm, ← Nat.cast_mul]
  exact unitReadout_protocol hφ hz _ (measurable_half_readout _ _ _) _ _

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

-- Count
section
open MeasureTheory ProbabilityTheory

namespace SqueezeSense

variable {X : Type} [Fintype X]

-- A centered indicator has subgaussian parameter 1/4. We use the single-variable
-- Hoeffding lemma on the finite alphabet, then tensorize the finite sums directly.
private lemma count_mgf (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (test : X → Bool) (t : ℝ) :
    (∑ x, P x * Real.exp (t * ((if test x = false then 1 else 0) -
      ∑ a, if test a = false then P a else 0))) ≤ Real.exp (t ^ 2 / 8) := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let p := PMF.ofFintype (fun x => ENNReal.ofReal (P x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hP i), h1, ENNReal.ofReal_one])
  let f : X → ℝ := fun x => if test x = false then 1 else 0
  have hp (x : X) : (p x).toReal = P x := ENNReal.toReal_ofReal (hP x)
  have hm : ∫ a, f a ∂p.toMeasure = ∑ a, if test a = false then P a else 0 := by
    rw [PMF.integral_eq_sum]
    simp only [hp, smul_eq_mul, f, mul_ite, mul_one, mul_zero]
  have hb : ∀ᵐ x ∂p.toMeasure, f x ∈ Set.Icc (0 : ℝ) 1 := by
    exact ae_of_all _ fun x => by unfold f; split <;> simp
  have h := (hasSubgaussianMGF_of_mem_Icc (measurable_of_countable f).aemeasurable hb).mgf_le t
  rw [mgf, PMF.integral_eq_sum, hm] at h
  simp only [hp, smul_eq_mul] at h
  apply h.trans_eq
  congr 1
  norm_num
  ring

private lemma count_chernoff (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (test : X → Bool) (n : ℕ) (t b : ℝ) :
    (∑ x : Fin n → X, if b ≤ t * (((Finset.univ.filter fun i : Fin n =>
        test (x i) = false).card : ℝ) - n * (∑ a, if test a = false then P a else 0))
        then ∏ i, P (x i) else 0) ≤ Real.exp (n * (t ^ 2 / 8) - b) := by
  let μ := ∑ a, if test a = false then P a else 0
  let W := fun a => P a * Real.exp (t * ((if test a = false then 1 else 0) - μ))
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), Finset.sum_mul, Real.exp_nat_mul]
  calc
    _ ≤ ∑ x : Fin n → X, ∏ i, W (x i) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hprod : 0 ≤ ∏ i, P (x i) := Finset.prod_nonneg fun i _ => hP (x i)
      unfold W
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      split
      · rename_i h
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hprod
      · rw [zero_mul]
        exact mul_nonneg hprod (Real.exp_pos _).le
    _ = (∑ a, W a) ^ n := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => X) (fun _ a => W a)]
      simp
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hP i) (Real.exp_pos _).le) (count_mgf P hP h1 test t) n

/-- Hoeffding's upper tail for the number of false outcomes in independent trials. -/
theorem count_upper (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (test : X → Bool) (n : ℕ) (d : ℝ) (hd : 0 < d) :
    (∑ x : Fin n → X, if (n : ℝ) * (∑ a, if test a = false then P a else 0) + n * d ≤
        ((Finset.univ.filter fun i : Fin n => test (x i) = false).card : ℝ)
        then ∏ i, P (x i) else 0) ≤ Real.exp (-2 * n * d ^ 2) := by
  have heq (A B : ℝ) : (4 * n * d ^ 2 ≤ 4 * d * (A - B)) ↔ B + n * d ≤ A := by
    rw [show 4 * n * d ^ 2 = 4 * d * (n * d) by ring, mul_le_mul_iff_right₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have h := count_chernoff P hP h1 test n (4 * d) (4 * n * d ^ 2)
  simp_rw [heq] at h
  exact h.trans_eq (congrArg Real.exp (by ring))

/-- Hoeffding's lower tail, using the negative exponential tilt. -/
theorem count_lower (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (test : X → Bool) (n : ℕ) (d : ℝ) (hd : 0 < d) :
    (∑ x : Fin n → X, if ((Finset.univ.filter fun i : Fin n => test (x i) = false).card : ℝ) ≤
        (n : ℝ) * (∑ a, if test a = false then P a else 0) - n * d
        then ∏ i, P (x i) else 0) ≤ Real.exp (-2 * n * d ^ 2) := by
  have heq (A B : ℝ) : (4 * n * d ^ 2 ≤ -4 * d * (A - B)) ↔ A ≤ B - n * d := by
    rw [show 4 * n * d ^ 2 = 4 * d * (n * d) by ring,
      show -4 * d * (A - B) = 4 * d * (B - A) by ring, mul_le_mul_iff_right₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have h := count_chernoff P hP h1 test n (-4 * d) (4 * n * d ^ 2)
  simp_rw [heq] at h
  exact h.trans_eq (congrArg Real.exp (by ring))

end SqueezeSense
end

-- Decoder
section
namespace SqueezeSense

/-- A finite union bound written for a deterministic decoder and unnormalized
error weights. Every wrong answer needs at least one failed test. -/
private theorem decoder_union {X R : Type} [Fintype X] [Fintype R] [DecidableEq R]
    (mass : X → ℝ) (hm : ∀ x, 0 ≤ mass x) (hm1 : ∑ x, mass x = 1)
    (a : X → R) (s : R) (bad : R → X → Prop) [∀ r x, Decidable (bad r x)]
    (hw : ∀ x, a x ≠ s → ∃ r, bad r x)
    (b : ℝ) (hb : ∀ r, (∑ x, if bad r x then mass x else 0) ≤ b)
    (hcard : Fintype.card R * b ≤ 1 / 3) :
    2 / 3 ≤ ∑ x, if a x = s then mass x else 0 := by
  have he : ∀ x, mass x ≤ (if a x = s then mass x else 0) +
      ∑ r, if bad r x then mass x else 0 := by
    intro x
    have hn (r : R) (_ : r ∈ Finset.univ) : 0 ≤ if bad r x then mass x else 0 := by
      split <;> simp [hm]
    split_ifs with h
    · exact le_add_of_nonneg_right (Finset.sum_nonneg hn)
    · rw [zero_add]
      obtain ⟨r, hr⟩ := hw x h
      simpa only [if_pos hr] using Finset.single_le_sum hn (Finset.mem_univ r)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x)
  rw [hm1, Finset.sum_add_distrib, Finset.sum_comm (f := fun x r =>
    if bad r x then mass x else 0)] at hsum
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun r _ => hb r)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  linarith only [hsum, hle, hcard]

private theorem decoder_bad {T : ℕ} (Y : (Fin T → Bool) → ℕ) (a : ℝ)
    (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool)) (hpick : IsMaxPick pick)
    (s : Fin T → Bool)
    (hw : (if a ≤ (Y (pick Y) : ℝ) then pick Y else zeroStr T) ≠ s) :
    ∃ r, r ≠ zeroStr T ∧ (if r = s then (Y r : ℝ) < a else a ≤ (Y r : ℝ)) := by
  split_ifs at hw with ha
  · exact ⟨pick Y, (hpick Y).1, by rw [if_neg hw]; exact ha⟩
  · have hs := (hpick Y).2 s (Ne.symm hw)
    refine ⟨s, Ne.symm hw, ?_⟩
    rw [if_pos rfl]
    exact lt_of_le_of_lt (Nat.cast_le.mpr hs) (lt_of_not_ge ha)

/-- Under a parity law all nonzero directions except the true one have
zero bias. A single lower-tail test for the true direction (if nonzero)
and upper-tail tests in all competing directions suffice for any maximizer. -/
theorem tableI_decoder (T n : ℕ) (z : ℝ)
    (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool)) (hpick : IsMaxPick pick)
    (s : Fin T → Bool) (P : (Fin T → Bool) → ℝ)
    (hP : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hmean : ∀ r : Fin T → Bool, r ≠ zeroStr T →
      (if r = s then 1/2 + Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T)/2 else 1/2) ≤
        (∑ y, if dotOdd y r = false then P y else 0) ∧
      (r ≠ s → (∑ y, if dotOdd y r = false then P y else 0) = 1/2))
    (htail : (2 : ℝ)^T * Real.exp (-2 * n *
      (Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T) / 4)^2) ≤ 1/3) :
    2/3 ≤ ∑ x : Fin n → Fin T → Bool,
      if decTableI T n z pick (List.ofFn ((blocksEquiv n T).symm x)) = s
      then ∏ j, P (x j) else 0 := by
  classical
  let d := Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T) / 4
  have hd : 0 < d := div_pos (Real.exp_pos _) (by norm_num)
  let a := (n : ℝ) / 2 + n / 4 * Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T)
  let Y := fun x => countEven T n (List.ofFn ((blocksEquiv n T).symm x))
  let bad := fun r x => r ≠ zeroStr T ∧
    (if r = s then (Y x r : ℝ) < a else a ≤ (Y x r : ℝ))
  let mass := fun x : Fin n → Fin T → Bool => ∏ j, P (x j)
  have hm (x) : 0 ≤ mass x := Finset.prod_nonneg fun i _ => hP (x i)
  have hm1 : ∑ x, mass x = 1 := by
    simpa only [h1, Finset.prod_const_one] using
      (Fintype.prod_sum (κ := fun _ : Fin n => Fin T → Bool) (fun _ x => P x)).symm
  have hY (x) (r) : Y x r =
      (Finset.univ.filter fun i : Fin n => dotOdd (x i) r = false).card := by
    simp only [Y, countEven, blockBits_ofFn, Equiv.apply_symm_apply]
  refine decoder_union mass hm hm1
    (fun x => decTableI T n z pick (List.ofFn ((blocksEquiv n T).symm x))) s bad
    (fun x => decoder_bad (Y x) a pick hpick s) (Real.exp (-2 * n * d ^ 2)) ?_ ?_
  · intro r
    by_cases hr : r = zeroStr T
    · simp [bad, hr, (Real.exp_pos _).le]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    by_cases he : r = s
    · have h := (hmean r hr).1
      rw [if_pos he] at h
      have ha : a ≤ (n : ℝ) * (∑ y, if dotOdd y r = false then P y else 0) - n * d := by
        dsimp only [a, d]
        linarith only [mul_le_mul_of_nonneg_left h hn]
      refine le_trans ?_ (count_lower P hP h1 (fun y => dotOdd y r) n d hd)
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : bad r x
      · have hu := hx.2
        rw [if_pos he, hY] at hu
        rw [if_pos hx, if_pos (hu.le.trans ha)]
      · rw [if_neg hx]
        split <;> first | exact hm x | exact le_rfl
    · have h := (hmean r hr).2 he
      have ha : (n : ℝ) * (∑ y, if dotOdd y r = false then P y else 0) + n * d = a := by
        rw [h]
        dsimp only [a, d]
        ring
      refine le_trans ?_ (count_upper P hP h1 (fun y => dotOdd y r) n d hd)
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : bad r x
      · have hu := hx.2
        rw [if_neg he, hY] at hu
        rw [if_pos hx, if_pos (ha.trans_le hu)]
      · rw [if_neg hx]
        split <;> first | exact hm x | exact le_rfl
  · simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
      Nat.cast_ofNat] using htail

end SqueezeSense
end

-- Attenuation
section
namespace SqueezeSense

/-- The secant bound on the relevant interval avoids replacing the exponent 2
by the larger constant coming from a first-order logarithmic bound. -/
private lemma atten_exp_secant (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 0.78) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have ha : Real.exp (-1.56) ≤ 0.22 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h := Real.sum_le_exp_of_nonneg (x := 1.56) (by norm_num) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h : 0 ≤ x / 0.78 := by positivity
  have hc := convexOn_exp.2 (Set.mem_univ (-1.56)) (Set.mem_univ 0)
    h (sub_nonneg.mpr ((div_le_one (by norm_num : (0 : ℝ) < 0.78)).mpr h1)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  rw [show x / 0.78 * -1.56 = -2 * x by ring] at hc
  refine hc.trans ?_
  calc
    _ ≤ x / 0.78 * 0.22 + (1 - x / 0.78) := by gcongr
    _ = 1 - x := by ring

theorem tableI_attenuation (z : ℝ) (hz : 1 ≤ z) (n T : ℕ) (hn : n ≤ T) :
    Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T) ≤ (1 - 2 * epsI z) ^ n := by
  have he : Real.exp (-z ^ 2 / 4) ≤ 0.78 := by
    refine (Real.exp_le_exp.mpr (show -z ^ 2 / 4 ≤ -(1 / 4) by nlinarith)).trans ?_
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h := Real.sum_le_exp_of_nonneg (x := 1 / 4) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hε := two_mul_epsI_le z hz
  have h := (atten_exp_secant _ (Real.exp_pos _).le he).trans (sub_le_sub_left hε 1)
  rw [mul_comm _ (T : ℝ), Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h T).trans
    (pow_le_pow_of_le_one (by linarith) (by linarith [epsI_nonneg z]) hn)

end SqueezeSense
end

-- UpperI
section
namespace SqueezeSense
open MeasureTheory ProbabilityTheory

private theorem tableI_tail (T : ℕ) (z : ℝ) :
    (2 : ℝ)^T * Real.exp (-2 * nTableI T z *
      (Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T) / 4)^2) ≤ 1/3 := by
  let u := Real.exp (-z ^ 2 / 4) * T
  let L := Real.log (3 * 2 ^ T)
  have hn : 8 * Real.exp (4 * u) * L ≤ nTableI T z := by
    unfold u L nTableI
    rw [← mul_assoc 4]
    exact Nat.le_ceil _
  have he : -2 * (nTableI T z : ℝ) * (Real.exp (-2 * Real.exp (-z ^ 2 / 4) * T) / 4)^2 ≤ -L := by
    rw [show -2 * Real.exp (-z ^ 2 / 4) * T = -(2 * u) by unfold u; ring,
      div_pow, Real.exp_neg, inv_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (2 * u) = 4 * u by push_cast; ring]
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity : (0:ℝ) ≤ 2^T)).trans ?_
  rw [Real.exp_neg, Real.exp_log (by positivity : (0:ℝ) < 3 * 2^T)]
  exact le_of_eq (by field_simp)

lemma epsI_half {z : ℝ} (hz : 1 ≤ z) : epsI z ≤ 1/2 := by
  have he := two_mul_epsI_le z hz
  have h' := Real.exp_le_one_iff.mpr (show -z ^ 2 / 4 ≤ 0 by nlinarith)
  linarith

theorem tableI_solves (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ)
    (hφ : IsPulseShape φ) (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool))
    (hpick : IsMaxPick pick) : Solves14 T (pulsedSig φ) (tableI T z pick) := by
  intro s
  let n := nTableI T z
  let P := noisyBlockLaw (epsI z) (parityPMF T s)
  have hn : ∀ y, 0 ≤ P y :=
    noisyBlockLaw_nonneg _ (epsI_nonneg z) (by linarith [epsI_half hz]) _
  apply success_of_real (readout_success (n := n) hT (parityLaw T s) _ (tableI_bit_meas z)
    _ hn (tableI_one_block z hz s) (decTableI T n z pick) (tableI T z pick) φ
    (tableI_acc hφ z (n*T) (decTableI T n z pick)) s)
  refine tableI_decoder T n z pick hpick s P hn (noisyBlockLaw_sum _ _) ?_ (tableI_tail T z)
  intro r hr
  unfold P
  rw [parity_mean _ (epsI_nonneg z) (epsI_half hz) s r hr]
  by_cases e : r = s
  · rw [if_pos e, if_pos e]
    have hw' : hw r ≤ T := by
      simpa [hw] using (Finset.card_filter_le (s := Finset.univ) (fun i => r i = true))
    exact ⟨by linarith [tableI_attenuation z hz (hw r) T hw'], fun h => (h e).elim⟩
  · simp [e]
end SqueezeSense
end

open SqueezeSense MeasureTheory ProbabilityTheory

theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ)
    (pick : ((Fin T → Bool) → ℕ) → (Fin T → Bool)) (hpick : IsMaxPick pick) :
    IsGaussProtocol z ((T : ℝ) * nTableI T z) (pulsedSig φ) (tableI T z pick) ∧
      Solves14 T (pulsedSig φ) (tableI T z pick) := by
  exact ⟨tableI_protocol T z hz φ hφ pick, tableI_solves T hT z hz φ hφ pick hpick⟩
