-- Prove2me | solution 1 for BudgetedAuctionLearning.Robustness.smoothed_potential_certificate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:45:50.322812+00:00
-- url     : https://prove2.me/submissions/281a09c6-ce4b-40d5-8885-0d4de44d2547

import Mathlib
import Definitions.hex_8f.hex_33.Def_BudgetedAuctionLearning_Robustness_DualPotential
import Theorems.hex_7b.hex_3d.Thm_BudgetedAuctionLearning_Robustness_dual_threshold_monotone
import Theorems.hex_ba.hex_d0.Thm_BudgetedAuctionLearning_Robustness_dual_threshold_at_zero
import Theorems.hex_d7.hex_40.Thm_BudgetedAuctionLearning_Robustness_smoothed_dual_properties

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.C

/-! Basic measurability and bounds. -/

lemma meas_vL : Measurable (fun v : ValuePair => (v.1 : ℝ)) :=
  measurable_subtype_coe.comp measurable_fst

lemma meas_vO : Measurable (fun v : ValuePair => (v.2 : ℝ)) :=
  measurable_subtype_coe.comp measurable_snd

lemma meas_roundValue : Measurable (fun p : ℝ≥0 × ValuePair => roundValue p.1 p.2) := by
  unfold roundValue
  refine (meas_vO.comp measurable_snd).mul (Measurable.ite ?_ measurable_const measurable_const)
  exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)

lemma meas_roundPayO (fmt : AuctionFormat) :
    Measurable (fun p : ℝ≥0 × ValuePair => roundPayO fmt p.1 p.2) := by
  unfold roundPayO auctionPayO
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)
  · cases fmt
    · exact measurable_coe_nnreal_real.comp measurable_fst
    · exact meas_vL.comp measurable_snd

lemma meas_roundPayL (fmt : AuctionFormat) :
    Measurable (fun p : ℝ≥0 × ValuePair => roundPayL fmt p.1 p.2) := by
  unfold roundPayL auctionPayL
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_lt (meas_vL.comp measurable_snd) (measurable_coe_nnreal_real.comp measurable_fst)
  · cases fmt
    · exact meas_vL.comp measurable_snd
    · exact measurable_coe_nnreal_real.comp measurable_fst

lemma meas_fv (a : FakeValue) : Measurable (fun v : ValuePair => (a.toFun v.2, v)) :=
  (a.measurable_toFun.comp measurable_snd).prodMk measurable_id

lemma roundValue_nonneg (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundValue b v := by
  unfold roundValue
  exact mul_nonneg v.2.2.1 (by split_ifs <;> norm_num)

lemma roundValue_le (b : ℝ≥0) (v : ValuePair) : roundValue b v ≤ (v.2 : ℝ) := by
  unfold roundValue
  have h0 := v.2.2.1
  split_ifs <;> simp [h0]

lemma roundValue_le_one (b : ℝ≥0) (v : ValuePair) : roundValue b v ≤ 1 :=
  (roundValue_le b v).trans v.2.2.2

lemma roundPayO_nonneg (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundPayO fmt b v := by
  unfold roundPayO auctionPayO
  split_ifs
  · cases fmt
    · exact b.2
    · exact v.1.2.1
  · exact le_rfl

lemma roundPayO_le (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) {M : ℝ} (hM : 1 ≤ M)
    (hb : (b : ℝ) ≤ M) : roundPayO fmt b v ≤ M := by
  unfold roundPayO auctionPayO
  split_ifs
  · cases fmt
    · exact hb
    · exact v.1.2.2.trans hM
  · linarith

lemma roundPayL_nonneg (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : 0 ≤ roundPayL fmt b v := by
  unfold roundPayL auctionPayL
  split_ifs
  · exact le_rfl
  · cases fmt
    · exact v.1.2.1
    · exact b.2

lemma roundPayL_le_one (fmt : AuctionFormat) (b : ℝ≥0) (v : ValuePair) : roundPayL fmt b v ≤ 1 := by
  unfold roundPayL auctionPayL
  split_ifs with h
  · exact zero_le_one
  · cases fmt
    · exact v.1.2.2
    · exact (not_lt.mp h).trans v.1.2.2

/-! Real-valued expectations. -/

noncomputable def U (D : Measure ValuePair) (a : FakeValue) : ℝ := ∫ v, roundValue (a.toFun v.2) v ∂D
noncomputable def Q (fmt : AuctionFormat) (D : Measure ValuePair) (a : FakeValue) : ℝ :=
  ∫ v, roundPayO fmt (a.toFun v.2) v ∂D
noncomputable def P (fmt : AuctionFormat) (D : Measure ValuePair) (a : FakeValue) : ℝ :=
  ∫ v, roundPayL fmt (a.toFun v.2) v ∂D

def Bdd (M : ℝ) (a : FakeValue) : Prop := ∀ x, ((a.toFun x : ℝ≥0) : ℝ) ≤ M

variable (D : Measure ValuePair) [IsProbabilityMeasure D]

lemma int_bdd {f : ValuePair → ℝ} (hf : Measurable f) {M : ℝ} (h0 : ∀ v, 0 ≤ f v) (h1 : ∀ v, f v ≤ M) :
    Integrable f D :=
  Integrable.of_bound (C := M) hf.aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 v)]; exact h1 v)

lemma int_U (a : FakeValue) : Integrable (fun v => roundValue (a.toFun v.2) v) D :=
  int_bdd D (meas_roundValue.comp (meas_fv a)) (fun v => roundValue_nonneg _ _)
    (fun v => roundValue_le_one _ _)

lemma int_Q (fmt : AuctionFormat) {a : FakeValue} {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) :
    Integrable (fun v => roundPayO fmt (a.toFun v.2) v) D :=
  int_bdd D ((meas_roundPayO fmt).comp (meas_fv a)) (fun v => roundPayO_nonneg _ _ _)
    (fun v => roundPayO_le _ _ _ hM (ha _))

lemma int_P (fmt : AuctionFormat) (a : FakeValue) :
    Integrable (fun v => roundPayL fmt (a.toFun v.2) v) D :=
  int_bdd D ((meas_roundPayL fmt).comp (meas_fv a)) (fun v => roundPayL_nonneg _ _ _)
    (fun v => roundPayL_le_one _ _ _)

lemma int_vO : Integrable (fun v : ValuePair => (v.2 : ℝ)) D :=
  int_bdd D meas_vO (fun v => v.2.2.1) (fun v => v.2.2.2)

lemma int_vL : Integrable (fun v : ValuePair => (v.1 : ℝ)) D :=
  int_bdd D meas_vL (fun v => v.1.2.1) (fun v => v.1.2.2)

lemma expValue_eq (a : FakeValue) : expValue D a = ENNReal.ofReal (U D a) := by
  unfold expValue U
  rw [ofReal_integral_eq_lintegral_ofReal (int_U D a)
    (Eventually.of_forall fun v => roundValue_nonneg _ _)]

lemma expPayO_eq (fmt : AuctionFormat) {a : FakeValue} {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) :
    expPayO fmt D a = ENNReal.ofReal (Q fmt D a) := by
  unfold expPayO Q
  rw [ofReal_integral_eq_lintegral_ofReal (int_Q D fmt hM ha)
    (Eventually.of_forall fun v => roundPayO_nonneg _ _ _)]

lemma expPayL_eq (fmt : AuctionFormat) (a : FakeValue) : expPayL fmt D a = ENNReal.ofReal (P fmt D a) := by
  unfold expPayL P
  rw [ofReal_integral_eq_lintegral_ofReal (int_P D fmt a)
    (Eventually.of_forall fun v => roundPayL_nonneg _ _ _)]

omit [IsProbabilityMeasure D] in
lemma U_nonneg (a : FakeValue) : 0 ≤ U D a := integral_nonneg fun _ => roundValue_nonneg _ _
omit [IsProbabilityMeasure D] in
lemma Q_nonneg (fmt : AuctionFormat) (a : FakeValue) : 0 ≤ Q fmt D a :=
  integral_nonneg fun _ => roundPayO_nonneg _ _ _
omit [IsProbabilityMeasure D] in
lemma P_nonneg (fmt : AuctionFormat) (a : FakeValue) : 0 ≤ P fmt D a :=
  integral_nonneg fun _ => roundPayL_nonneg _ _ _

omit [IsProbabilityMeasure D] in
lemma meanO_nonneg : 0 ≤ meanOptimizerValue D := integral_nonneg fun v => v.2.2.1

lemma expPayL_toReal (fmt : AuctionFormat) (a : FakeValue) : (expPayL fmt D a).toReal = P fmt D a := by
  rw [expPayL_eq, ENNReal.toReal_ofReal (P_nonneg D fmt a)]

/-! Truncation of fake values. -/

noncomputable def trunc (M : ℝ≥0) (a : FakeValue) : FakeValue :=
  ⟨fun x => min (a.toFun x) M, a.measurable_toFun.min measurable_const⟩

lemma bdd_trunc (M : ℝ≥0) (a : FakeValue) : Bdd M (trunc M a) := fun x => by
  show ((min (a.toFun x) M : ℝ≥0) : ℝ) ≤ M
  exact_mod_cast min_le_right _ _

lemma vL_lt_min {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    ((v.1 : ℝ) < ((min b M : ℝ≥0) : ℝ)) ↔ (v.1 : ℝ) < (b : ℝ) := by
  rw [NNReal.coe_min, lt_min_iff]
  exact and_iff_left (v.1.2.2.trans_lt hM)

lemma roundValue_min {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundValue (min b M) v = roundValue b v := by
  unfold roundValue
  simp only [vL_lt_min hM]

lemma roundPayL_min (fmt : AuctionFormat) {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundPayL fmt (min b M) v = roundPayL fmt b v := by
  unfold roundPayL auctionPayL
  by_cases h : (v.1 : ℝ) < (b : ℝ)
  · rw [if_pos h, if_pos ((vL_lt_min hM v).2 h)]
  · rw [if_neg h, if_neg (mt (vL_lt_min hM v).1 h)]
    have : min b M = b := by
      refine min_eq_left ?_
      have : (b : ℝ) ≤ M := (not_lt.mp h).trans (v.1.2.2.trans hM.le)
      exact_mod_cast this
    rw [this]

lemma roundPayO_min_le (fmt : AuctionFormat) {M b : ℝ≥0} (hM : (1 : ℝ) < M) (v : ValuePair) :
    roundPayO fmt (min b M) v ≤ roundPayO fmt b v := by
  unfold roundPayO auctionPayO
  by_cases h : (v.1 : ℝ) < (b : ℝ)
  · rw [if_pos h, if_pos ((vL_lt_min hM v).2 h)]
    cases fmt
    · exact_mod_cast min_le_left b M
    · exact le_rfl
  · rw [if_neg h, if_neg (mt (vL_lt_min hM v).1 h)]

lemma expValue_trunc {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expValue D (trunc M a) = expValue D a := by
  unfold expValue
  refine lintegral_congr fun v => ?_
  exact congrArg _ (roundValue_min hM v)

lemma expPayL_trunc (fmt : AuctionFormat) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expPayL fmt D (trunc M a) = expPayL fmt D a := by
  unfold expPayL
  refine lintegral_congr fun v => ?_
  exact congrArg _ (roundPayL_min fmt hM v)

omit [IsProbabilityMeasure D] in
lemma expPayO_trunc_le (fmt : AuctionFormat) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    expPayO fmt D (trunc M a) ≤ expPayO fmt D a := by
  unfold expPayO
  refine lintegral_mono fun v => ?_
  exact ENNReal.ofReal_le_ofReal (roundPayO_min_le fmt hM v)

/-! The dual function. -/

noncomputable def obj (fmt : AuctionFormat) (D : Measure ValuePair) (ρL μ lam g : ℝ) (a : FakeValue) : ℝ :=
  U D a - μ * lam * Q fmt D a + g * (ρL - lam * P fmt D a)

noncomputable def term (fmt : AuctionFormat) (D : Measure ValuePair) (ρL μ lam g : ℝ) (a : FakeValue) : EReal :=
  (((expValue D a : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * expPayO fmt D a : ℝ≥0∞) : EReal)) +
      ((g * (ρL - lam * (expPayL fmt D a).toReal) : ℝ) : EReal)

omit [IsProbabilityMeasure D] in
lemma dual_def (fmt : AuctionFormat) (ρL μ lam g : ℝ) :
    dualFunction fmt D ρL μ lam g = ⨆ a, term fmt D ρL μ lam g a := rfl

lemma term_eq (fmt : AuctionFormat) (ρL μ lam g : ℝ) (hμl : 0 ≤ μ * lam) {a : FakeValue} {M : ℝ}
    (hM : 1 ≤ M) (ha : Bdd M a) :
    term fmt D ρL μ lam g a = ((obj fmt D ρL μ lam g a : ℝ) : EReal) := by
  unfold term obj
  rw [expValue_eq, expPayO_eq D fmt hM ha, expPayL_toReal, ← ENNReal.ofReal_mul hμl,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left (U_nonneg D a),
    max_eq_left (mul_nonneg hμl (Q_nonneg D fmt a)), ← EReal.coe_sub, ← EReal.coe_add]

lemma term_le_trunc (fmt : AuctionFormat) (ρL μ lam g : ℝ) {M : ℝ≥0} (hM : (1 : ℝ) < M) (a : FakeValue) :
    term fmt D ρL μ lam g a ≤ term fmt D ρL μ lam g (trunc M a) := by
  unfold term
  rw [expValue_trunc D hM, expPayL_trunc D fmt hM]
  refine add_le_add (EReal.sub_le_sub le_rfl ?_) le_rfl
  exact EReal.coe_ennreal_le_coe_ennreal_iff.2
    (mul_le_mul le_rfl (expPayO_trunc_le D fmt hM a) zero_le zero_le)

lemma dual_le (fmt : AuctionFormat) (ρL μ lam g : ℝ) (hμl : 0 ≤ μ * lam) {M : ℝ} (hM : 1 < M)
    (c : EReal) :
    dualFunction fmt D ρL μ lam g ≤ c ↔
      ∀ a, Bdd M a → ((obj fmt D ρL μ lam g a : ℝ) : EReal) ≤ c := by
  rw [dual_def]
  constructor
  · intro h a ha
    rw [← term_eq D fmt ρL μ lam g hμl hM.le ha]
    exact (le_iSup (term fmt D ρL μ lam g) a).trans h
  · intro h
    refine iSup_le fun a => ?_
    have hM' : (1 : ℝ) < (M.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal M (by linarith)]; exact hM
    have hb : Bdd M (trunc M.toNNReal a) := by
      have := bdd_trunc M.toNNReal a
      rwa [Real.coe_toNNReal M (by linarith)] at this
    refine (term_le_trunc D fmt ρL μ lam g hM' a).trans ?_
    rw [term_eq D fmt ρL μ lam g hμl hM.le hb]
    exact h _ hb

/-! Randomized fake values. -/

lemma meas_ofReal_value (v : ValuePair) : Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundValue b v)) :=
  (meas_roundValue.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
lemma meas_ofReal_payO (fmt : AuctionFormat) (v : ValuePair) :
    Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundPayO fmt b v)) :=
  ((meas_roundPayO fmt).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
lemma meas_ofReal_payL (fmt : AuctionFormat) (v : ValuePair) :
    Measurable (fun b : ℝ≥0 => ENNReal.ofReal (roundPayL fmt b v)) :=
  ((meas_roundPayL fmt).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal

noncomputable def mixK (t : ℝ) (a b : FakeValue) : Kernel I ℝ≥0 where
  toFun x := ENNReal.ofReal t • Measure.dirac (a.toFun x) + ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp a.measurable_toFun)).const_mul _).add
      (((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp b.measurable_toFun)).const_mul _)

noncomputable def mixV (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : FakeValue) : RandomizedFakeValue :=
  ⟨mixK t a b, ⟨fun x => ⟨by
    show (ENNReal.ofReal t • Measure.dirac (a.toFun x) +
      ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun x)) Set.univ = 1
    simp only [Measure.coe_add, Pi.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ht0 (by linarith)]
    simp⟩⟩⟩

lemma lint_mix (t : ℝ) (a b : FakeValue) (f : ℝ≥0 → ValuePair → ℝ≥0∞)
    (hf : ∀ v, Measurable (fun c => f c v))
    (ha : Measurable (fun v : ValuePair => f (a.toFun v.2) v)) :
    ∫⁻ v, ∫⁻ c, f c v ∂(mixK t a b v.2) ∂D =
      ENNReal.ofReal t * (∫⁻ v, f (a.toFun v.2) v ∂D) +
        ENNReal.ofReal (1 - t) * (∫⁻ v, f (b.toFun v.2) v ∂D) := by
  have h : ∀ v : ValuePair, ∫⁻ c, f c v ∂(mixK t a b v.2) =
      ENNReal.ofReal t * f (a.toFun v.2) v + ENNReal.ofReal (1 - t) * f (b.toFun v.2) v := by
    intro v
    show ∫⁻ c, f c v ∂(ENNReal.ofReal t • Measure.dirac (a.toFun v.2) +
      ENNReal.ofReal (1 - t) • Measure.dirac (b.toFun v.2)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (hf v), lintegral_dirac' _ (hf v)]
    rfl
  simp only [h]
  rw [lintegral_add_left (ha.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma rand_mix (fmt : AuctionFormat) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : FakeValue) {M : ℝ}
    (hM : 1 ≤ M) (ha : Bdd M a) (hb : Bdd M b) :
    randValue D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * U D a + (1 - t) * U D b) ∧
    randPayO fmt D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * Q fmt D a + (1 - t) * Q fmt D b) ∧
    randPayL fmt D (mixV t ht0 ht1 a b) = ENNReal.ofReal (t * P fmt D a + (1 - t) * P fmt D b) := by
  have ht' : 0 ≤ 1 - t := by linarith
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      ENNReal.ofReal t * ENNReal.ofReal x + ENNReal.ofReal (1 - t) * ENNReal.ofReal y =
        ENNReal.ofReal (t * x + (1 - t) * y) := by
    intro x y hx hy
    rw [← ENNReal.ofReal_mul ht0, ← ENNReal.ofReal_mul ht',
      ← ENNReal.ofReal_add (mul_nonneg ht0 hx) (mul_nonneg ht' hy)]
  refine ⟨?_, ?_, ?_⟩
  · rw [← key _ _ (U_nonneg D a) (U_nonneg D b), ← expValue_eq, ← expValue_eq]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundValue c v)) meas_ofReal_value
      (meas_roundValue.comp (meas_fv a)).ennreal_ofReal
  · rw [← key _ _ (Q_nonneg D fmt a) (Q_nonneg D fmt b), ← expPayO_eq D fmt hM ha,
      ← expPayO_eq D fmt hM hb]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundPayO fmt c v)) (meas_ofReal_payO fmt)
      ((meas_roundPayO fmt).comp (meas_fv a)).ennreal_ofReal
  · rw [← key _ _ (P_nonneg D fmt a) (P_nonneg D fmt b), ← expPayL_eq, ← expPayL_eq]
    exact lint_mix D t a b (fun c v => ENNReal.ofReal (roundPayL fmt c v)) (meas_ofReal_payL fmt)
      ((meas_roundPayL fmt).comp (meas_fv a)).ennreal_ofReal

/-! The Lagrangian benchmark. -/

lemma lint_vO : ∫⁻ v, ENNReal.ofReal (v.2 : ℝ) ∂D = ENNReal.ofReal (meanOptimizerValue D) := by
  unfold meanOptimizerValue
  rw [ofReal_integral_eq_lintegral_ofReal (int_vO D) (Eventually.of_forall fun v => v.2.2.1)]

lemma randValue_le (V : RandomizedFakeValue) : randValue D V ≤ ENNReal.ofReal (meanOptimizerValue D) := by
  rw [← lint_vO]
  refine lintegral_mono fun v => ?_
  have := V.isMarkov
  calc ∫⁻ b, ENNReal.ofReal (roundValue b v) ∂(V.kernel v.2)
      ≤ ∫⁻ _, ENNReal.ofReal (v.2 : ℝ) ∂(V.kernel v.2) :=
        lintegral_mono fun b => ENNReal.ofReal_le_ofReal (roundValue_le _ _)
    _ = ENNReal.ofReal (v.2 : ℝ) := by simp

lemma bench_le (fmt : AuctionFormat) (ρL μ : ℝ) :
    lagrangianBenchmark fmt D ρL μ ≤ ((meanOptimizerValue D : ℝ) : EReal) := by
  unfold lagrangianBenchmark
  refine iSup_le fun V => iSup_le fun lam => iSup_le fun _ => ?_
  calc ((randValue D V : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * randPayO fmt D V : ℝ≥0∞) : EReal)
      ≤ ((randValue D V : ℝ≥0∞) : EReal) - 0 :=
        EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)
    _ = ((randValue D V : ℝ≥0∞) : EReal) := sub_zero _
    _ ≤ ((ENNReal.ofReal (meanOptimizerValue D) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.2 (randValue_le D V)
    _ = ((meanOptimizerValue D : ℝ) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (meanO_nonneg D)]

omit [IsProbabilityMeasure D] in
lemma le_bench (fmt : AuctionFormat) (ρL μ : ℝ) (V : RandomizedFakeValue) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ENNReal.ofReal ρL ≤ ENNReal.ofReal lam * randPayL fmt D V) :
    ((randValue D V : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * randPayO fmt D V : ℝ≥0∞) : EReal)
      ≤ lagrangianBenchmark fmt D ρL μ :=
  le_iSup_of_le V (le_iSup_of_le lam (le_iSup_of_le (show _ ∧ _ from ⟨hl, h⟩) le_rfl))

/-- Two-point mixtures of bounded fake values are admissible in program (5). -/
lemma le_bench_mix (fmt : AuctionFormat) (ρL μ : ℝ) (hμ : 0 ≤ μ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (a b : FakeValue) {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) (hb : Bdd M b) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ρL ≤ lam * (t * P fmt D a + (1 - t) * P fmt D b)) :
    ((t * (U D a - μ * lam * Q fmt D a) + (1 - t) * (U D b - μ * lam * Q fmt D b) : ℝ) : EReal)
      ≤ lagrangianBenchmark fmt D ρL μ := by
  have ht' : 0 ≤ 1 - t := by linarith
  obtain ⟨h1, h2, h3⟩ := rand_mix D fmt t ht0 ht1 a b hM ha hb
  have := le_bench D fmt ρL μ (mixV t ht0 ht1 a b) lam hl (by
    rw [h3, ← ENNReal.ofReal_mul hl]; exact ENNReal.ofReal_le_ofReal h)
  have hQ : 0 ≤ t * Q fmt D a + (1 - t) * Q fmt D b :=
    add_nonneg (mul_nonneg ht0 (Q_nonneg D fmt a)) (mul_nonneg ht' (Q_nonneg D fmt b))
  have hU : 0 ≤ t * U D a + (1 - t) * U D b :=
    add_nonneg (mul_nonneg ht0 (U_nonneg D a)) (mul_nonneg ht' (U_nonneg D b))
  rw [h1, h2, ← ENNReal.ofReal_mul (mul_nonneg hμ hl), EReal.coe_ennreal_ofReal,
    EReal.coe_ennreal_ofReal, max_eq_left hU,
    max_eq_left (mul_nonneg (mul_nonneg hμ hl) hQ), ← EReal.coe_sub] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

lemma le_bench_det (fmt : AuctionFormat) (ρL μ : ℝ) (hμ : 0 ≤ μ)
    (a : FakeValue) {M : ℝ} (hM : 1 ≤ M) (ha : Bdd M a) (lam : ℝ) (hl : 0 ≤ lam)
    (h : ρL ≤ lam * P fmt D a) :
    ((U D a - μ * lam * Q fmt D a : ℝ) : EReal) ≤ lagrangianBenchmark fmt D ρL μ := by
  have := le_bench_mix D fmt ρL μ hμ 1 zero_le_one le_rfl a a hM ha ha lam hl (by simpa using h)
  simpa using this

/-! A one-constraint Lagrange duality lemma for two-point mixtures. -/

/-! The small constant bid. -/

noncomputable def cst (b : ℝ≥0) : FakeValue := ⟨fun _ => b, measurable_const⟩

lemma bdd_cst (b : ℝ≥0) (M : ℝ) (h : (b : ℝ) ≤ M) : Bdd M (cst b) := fun _ => h

noncomputable def mass (δ : ℝ) : ℝ := D.real {v : ValuePair | δ ≤ (v.1 : ℝ)}

lemma ms_ge (δ : ℝ) : MeasurableSet {v : ValuePair | δ ≤ (v.1 : ℝ)} :=
  measurableSet_le measurable_const meas_vL

lemma exists_mass (hEL : 0 < meanLearnerValue D) : ∃ δ0 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 ∧ 0 < mass D δ0 := by
  by_contra hc
  push Not at hc
  have hz : ∀ n : ℕ, D {v : ValuePair | (1 : ℝ) / (n + 1) ≤ (v.1 : ℝ)} = 0 := by
    intro n
    have := hc (1 / (n + 1)) (by positivity) (by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    have h0 : mass D (1 / (n + 1)) = 0 := le_antisymm this measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h0
  have hpos : D {v : ValuePair | 0 < (v.1 : ℝ)} = 0 := by
    have : {v : ValuePair | 0 < (v.1 : ℝ)} ⊆ ⋃ n : ℕ, {v : ValuePair | (1 : ℝ) / (n + 1) ≤ (v.1 : ℝ)} := by
      intro v hv
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hv
      exact Set.mem_iUnion.2 ⟨n, hn.le⟩
    exact measure_mono_null this (measure_iUnion_null hz)
  have : (fun v : ValuePair => (v.1 : ℝ)) =ᵐ[D] 0 := by
    refine measure_mono_null (fun v hv => ?_) hpos
    exact lt_of_le_of_ne v.1.2.1 (Ne.symm hv)
  have h0 : meanLearnerValue D = 0 := by
    unfold meanLearnerValue
    rw [integral_congr_ae this]; simp
  linarith

lemma mass_anti {δ δ' : ℝ} (h : δ ≤ δ') : mass D δ' ≤ mass D δ :=
  measureReal_mono fun _ hv => le_trans h hv

lemma P_cst_ge (fmt : AuctionFormat) (δ : ℝ≥0) :
    ∫ v in {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)},
        (match fmt with | .firstPrice => (v.1 : ℝ) | .secondPrice => (δ : ℝ)) ∂D ≤ P fmt D (cst δ) := by
  rw [← integral_indicator (ms_ge _)]
  refine integral_mono (Integrable.indicator ?_ (ms_ge _)) (int_P D fmt _) (fun v => ?_)
  · cases fmt
    · exact int_vL D
    · exact integrable_const _
  · by_cases h : (δ : ℝ) ≤ (v.1 : ℝ)
    · rw [Set.indicator_of_mem (show v ∈ {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)} from h)]
      have h' : ¬ (v.1 : ℝ) < (δ : ℝ) := not_lt.mpr h
      cases fmt <;> simp [roundPayL, auctionPayL, cst, h']
    · rw [Set.indicator_of_notMem (show v ∉ {v : ValuePair | (δ : ℝ) ≤ (v.1 : ℝ)} from h)]
      exact roundPayL_nonneg _ _ _

lemma setInt_const (δ c : ℝ) :
    ∫ _ in {v : ValuePair | δ ≤ (v.1 : ℝ)}, c ∂D = mass D δ * c := by
  rw [setIntegral_const, smul_eq_mul]; rfl

lemma P_cst_ge_mass (fmt : AuctionFormat) (δ : ℝ≥0) : (δ : ℝ) * mass D δ ≤ P fmt D (cst δ) := by
  refine le_trans ?_ (P_cst_ge D fmt δ)
  rw [mul_comm, ← setInt_const]
  refine setIntegral_mono_on (integrable_const _).integrableOn ?_ (ms_ge _) (fun v hv => ?_)
  · cases fmt
    · exact (int_vL D).integrableOn
    · exact (integrable_const _).integrableOn
  · cases fmt
    · exact hv
    · exact le_rfl

lemma tendsto_mid : Tendsto (fun n : ℕ => D.real {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)})
    atTop (𝓝 0) := by
  let s : ℕ → Set ValuePair := fun n => {v | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)}
  have hs : ∀ n, MeasurableSet (s n) := fun n =>
    (measurableSet_lt measurable_const meas_vL).inter (measurableSet_lt meas_vL measurable_const)
  have hanti : Antitone s := by
    intro m n hmn v hv
    refine ⟨hv.1, hv.2.trans_le ?_⟩
    exact Nat.one_div_le_one_div hmn
  have hempty : (⋂ n, s n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun v hv => ?_
    have h0 := (Set.mem_iInter.1 hv 0).1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) h0
    exact lt_asymm hn (Set.mem_iInter.1 hv n).2
  have := tendsto_measure_iInter_atTop (μ := D) (fun n => (hs n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at this
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this

/-- A small constant bid costs the optimizer almost nothing at the learner's matching multiplier. -/
lemma small_bid (fmt : AuctionFormat) (ρL : ℝ) (hρL : 0 < ρL) (hEL : 0 < meanLearnerValue D)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ : ℝ≥0, (0 : ℝ) < δ ∧ (δ : ℝ) ≤ 1 ∧ 0 < P fmt D (cst δ) ∧
      ρL / P fmt D (cst δ) * Q fmt D (cst δ) < τ := by
  obtain ⟨δ0, hδ0, hδ01, hm⟩ := exists_mass D hEL
  have key : ∀ δ : ℝ≥0, (0 : ℝ) < δ → (δ : ℝ) ≤ δ0 → 0 < P fmt D (cst δ) := by
    intro δ hδ hle
    exact lt_of_lt_of_le (mul_pos hδ (lt_of_lt_of_le hm (mass_anti D hle))) (P_cst_ge_mass D fmt δ)
  cases fmt
  · -- first price
    set κ := ∫ v in {v : ValuePair | δ0 ≤ (v.1 : ℝ)}, (v.1 : ℝ) ∂D with hκ
    have hκpos : 0 < κ := by
      have h1 : mass D δ0 * δ0 ≤ κ := by
        rw [← setInt_const]
        exact setIntegral_mono_on (integrable_const _).integrableOn (int_vL D).integrableOn (ms_ge _)
          (fun v hv => hv)
      exact lt_of_lt_of_le (mul_pos hm hδ0) h1
    set d : ℝ := min δ0 (τ * κ / (2 * ρL)) with hd
    have hdpos : 0 < d := lt_min hδ0 (by positivity)
    have hdc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hdpos.le
    refine ⟨d.toNNReal, by rw [hdc]; exact hdpos, by rw [hdc]; exact (min_le_left _ _).trans hδ01,
      key _ (by rw [hdc]; exact hdpos) (by rw [hdc]; exact min_le_left _ _), ?_⟩
    have hP : κ ≤ P .firstPrice D (cst d.toNNReal) := by
      refine le_trans ?_ (P_cst_ge D .firstPrice d.toNNReal)
      simp only [hdc]
      refine setIntegral_mono_set (int_vL D).integrableOn
        (Eventually.of_forall fun v => v.1.2.1) (Eventually.of_forall fun v hv => ?_)
      exact le_trans (min_le_left _ _) (show δ0 ≤ (v.1 : ℝ) from hv)
    have hQ : Q .firstPrice D (cst d.toNNReal) ≤ d := by
      have hb : Bdd 1 (cst d.toNNReal) := bdd_cst _ _ (by rw [hdc]; exact (min_le_left _ _).trans hδ01)
      have := integral_mono (int_Q D .firstPrice le_rfl hb) (integrable_const d) (fun v => by
        show roundPayO .firstPrice d.toNNReal v ≤ d
        unfold roundPayO auctionPayO
        split_ifs
        · exact hdc.le
        · exact hdpos.le)
      simpa [Q] using this
    have hPpos : 0 < P .firstPrice D (cst d.toNNReal) := lt_of_lt_of_le hκpos hP
    rw [div_mul_eq_mul_div, div_lt_iff₀ hPpos]
    have h1 : ρL * Q .firstPrice D (cst d.toNNReal) ≤ τ * κ / 2 := by
      have h2 : d ≤ τ * κ / (2 * ρL) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      have := mul_le_mul_of_nonneg_left hQ hρL.le
      nlinarith
    have : τ * κ ≤ τ * P .firstPrice D (cst d.toNNReal) := mul_le_mul_of_nonneg_left hP hτ.le
    have : 0 < τ * κ := mul_pos hτ hκpos
    linarith
  · -- second price
    have hlim := tendsto_mid D
    have hev : ∀ᶠ n : ℕ in atTop,
        D.real {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < 1 / (n + 1)} < τ * mass D δ0 / (2 * ρL) :=
      hlim.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n + 1) < δ0 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ0)
    obtain ⟨n, hn, hn2⟩ := (hev.and hev2).exists
    set d : ℝ := 1 / (n + 1) with hd
    have hdpos : 0 < d := by positivity
    have hdc : ((d.toNNReal : ℝ≥0) : ℝ) = d := Real.coe_toNNReal d hdpos.le
    have hPpos : 0 < P .secondPrice D (cst d.toNNReal) :=
      key _ (by rw [hdc]; exact hdpos) (by rw [hdc]; exact hn2.le)
    refine ⟨d.toNNReal, by rw [hdc]; exact hdpos, by rw [hdc]; exact hn2.le.trans hδ01, hPpos, ?_⟩
    have hP : d * mass D δ0 ≤ P .secondPrice D (cst d.toNNReal) := by
      refine le_trans ?_ (P_cst_ge_mass D .secondPrice d.toNNReal)
      rw [hdc]
      exact mul_le_mul_of_nonneg_left (mass_anti D hn2.le) hdpos.le
    set s := {v : ValuePair | 0 < (v.1 : ℝ) ∧ (v.1 : ℝ) < d} with hs
    have hsm : MeasurableSet s :=
      (measurableSet_lt measurable_const meas_vL).inter (measurableSet_lt meas_vL measurable_const)
    have hQ : Q .secondPrice D (cst d.toNNReal) ≤ d * D.real s := by
      have hb : Bdd 1 (cst d.toNNReal) := bdd_cst _ _ (by rw [hdc]; exact hn2.le.trans hδ01)
      have := integral_mono (int_Q D .secondPrice le_rfl hb)
        ((integrable_const d).indicator hsm) (fun v => by
        show roundPayO .secondPrice d.toNNReal v ≤ s.indicator (fun _ => d) v
        unfold roundPayO auctionPayO
        rw [hdc]
        split_ifs with h
        · rcases v.1.2.1.lt_or_eq with h0 | h0
          · rw [Set.indicator_of_mem (show v ∈ s from ⟨h0, h⟩)]; exact h.le
          · simp only
            rw [← h0]
            exact Set.indicator_nonneg (fun _ _ => hdpos.le) _
        · exact Set.indicator_nonneg (fun _ _ => hdpos.le) _)
      rw [integral_indicator hsm, setIntegral_const, smul_eq_mul, mul_comm] at this
      exact this
    rw [div_mul_eq_mul_div, div_lt_iff₀ hPpos]
    have h1 : ρL * D.real s < τ * mass D δ0 / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hn
      nlinarith
    have h2 : ρL * Q .secondPrice D (cst d.toNNReal) ≤ d * (ρL * D.real s) := by
      have := mul_le_mul_of_nonneg_left hQ hρL.le
      nlinarith
    have h3 : d * (ρL * D.real s) < d * (τ * mass D δ0 / 2) := mul_lt_mul_of_pos_left h1 hdpos
    have h4 : τ * (d * mass D δ0) ≤ τ * P .secondPrice D (cst d.toNNReal) :=
      mul_le_mul_of_nonneg_left hP hτ.le
    have h5 : 0 < τ * (d * mass D δ0) := mul_pos hτ (mul_pos hdpos hm)
    nlinarith

/-- With `E[v_L] > 0` the benchmark is a real number. -/
lemma bench_real (fmt : AuctionFormat) (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ)
    (hEL : 0 < meanLearnerValue D) : ∃ r : ℝ, lagrangianBenchmark fmt D ρL μ = (r : EReal) := by
  obtain ⟨δ, hδ, hδ1, hP, -⟩ := small_bid D fmt ρL hρL hEL 1 one_pos
  have h := le_bench_det D fmt ρL μ hμ (cst δ) (M := 1) le_rfl (bdd_cst _ _ hδ1)
    (ρL / P fmt D (cst δ)) (div_nonneg hρL.le hP.le) (by rw [div_mul_cancel₀ _ hP.ne'])
  have h' := bench_le D fmt ρL μ
  refine ⟨(lagrangianBenchmark fmt D ρL μ).toReal, (EReal.coe_toReal ?_ ?_).symm⟩
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h'
  · intro hb
    rw [hb] at h
    exact absurd h (not_le.mpr (EReal.bot_lt_coe _))

end Dev.C
end BudgetedAuctionLearning.Robustness
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Thr
open Dev.C

variable (fmt : AuctionFormat) (D : Measure ValuePair) [IsProbabilityMeasure D]

noncomputable def gs (ρL μ lam : ℝ) : ℝ := (dualThreshold fmt D ρL μ lam).toReal

/-- `g★` is a real number in `[g★(0), 0]`, and the supremum defining it is attained. -/
lemma facts (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D) (r : ℝ)
    (hr : lagrangianBenchmark fmt D ρL μ = (r : EReal)) (lam : ℝ) (hl : 0 ≤ lam) :
    dualThreshold fmt D ρL μ lam = ((gs fmt D ρL μ lam : ℝ) : EReal) ∧
    gs fmt D ρL μ 0 ≤ gs fmt D ρL μ lam ∧ gs fmt D ρL μ lam ≤ 0 ∧
    ∀ M : ℝ, 1 < M → ∀ a, Bdd M a → obj fmt D ρL μ lam (gs fmt D ρL μ lam) a ≤ r := by
  have hm : 0 ≤ μ * lam := mul_nonneg hμ hl
  have hle0 : ∀ x : ℝ, dualThreshold fmt D ρL μ x ≤ 0 := by
    intro x
    unfold dualThreshold
    exact iSup_le fun g => iSup_le fun hg => by exact_mod_cast hg.1
  have h0 : ⊥ < dualThreshold fmt D ρL μ 0 := by
    rw [(dual_threshold_at_zero fmt D ρL μ hρL hμ).1, hr, ← EReal.coe_sub, ← EReal.coe_neg,
      ← EReal.coe_div]
    exact EReal.bot_lt_coe _
  have hmono := dual_threshold_monotone fmt D ρL μ hρL hμ (Set.self_mem_Ici) (show lam ∈ Set.Ici (0:ℝ) from hl) hl
  have hne_bot : ∀ x : ℝ, dualThreshold fmt D ρL μ 0 ≤ dualThreshold fmt D ρL μ x →
      dualThreshold fmt D ρL μ x = ((gs fmt D ρL μ x : ℝ) : EReal) := by
    intro x hx
    refine (EReal.coe_toReal ?_ ?_).symm
    · exact ne_top_of_le_ne_top EReal.zero_ne_top (hle0 x)
    · exact (h0.trans_le hx).ne'
  have e0 := hne_bot 0 le_rfl
  have el := hne_bot lam hmono
  refine ⟨el, ?_, ?_, ?_⟩
  · rw [e0, el] at hmono
    exact_mod_cast hmono
  · have := hle0 lam
    rw [el] at this
    exact_mod_cast this
  intro M hM a ha
  set S : Set ℝ := {g | g ≤ 0 ∧ dualFunction fmt D ρL μ lam g ≤ (r : EReal)} with hS
  have hdt : dualThreshold fmt D ρL μ lam = ⨆ (g : ℝ) (_ : g ∈ S), (g : EReal) := by
    unfold dualThreshold; rw [hr]; rfl
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exfalso
      have : dualThreshold fmt D ρL μ lam = ⊥ := by
        rw [hdt, he]; simp
      rw [el] at this
      exact EReal.coe_ne_bot _ this
    · exact hne
  have hbdd : BddAbove S := ⟨0, fun g hg => hg.1⟩
  have hsup : gs fmt D ρL μ lam = sSup S := by
    have h1 : dualThreshold fmt D ρL μ lam = ((sSup S : ℝ) : EReal) := by
      rw [hdt]
      refine le_antisymm (iSup_le fun g => iSup_le fun hg => EReal.coe_le_coe_iff.2 (le_csSup hbdd hg)) ?_
      have hle : (⨆ (g : ℝ) (_ : g ∈ S), (g : EReal)) = ((gs fmt D ρL μ lam : ℝ) : EReal) := by
        rw [← hdt, el]
      rw [hle, EReal.coe_le_coe_iff]
      refine csSup_le hSne fun g hg => ?_
      have : (g : EReal) ≤ ⨆ (g : ℝ) (_ : g ∈ S), (g : EReal) :=
        le_iSup_of_le g (le_iSup_of_le hg le_rfl)
      rw [hle] at this
      exact_mod_cast this
    rw [el] at h1
    exact_mod_cast h1
  have hcl : IsClosed {g : ℝ | obj fmt D ρL μ lam g a ≤ r} := by
    unfold obj
    exact isClosed_le (by fun_prop) continuous_const
  have hsub : S ⊆ {g : ℝ | obj fmt D ρL μ lam g a ≤ r} := by
    intro g hg
    have := (dual_le D fmt ρL μ lam g hm hM r).1 hg.2 a ha
    exact_mod_cast this
  rw [hsup]
  exact closure_minimal hsub hcl (csSup_mem_closure hSne hbdd)

lemma gs_mono (ρL μ : ℝ) (hρL : 0 < ρL) (hμ : 0 ≤ μ) (hEL : 0 < meanLearnerValue D) :
    MonotoneOn (gs fmt D ρL μ) (Set.Ici 0) := by
  obtain ⟨r, hr⟩ := bench_real D fmt ρL μ hρL hμ hEL
  intro a ha b hb hab
  have := dual_threshold_monotone fmt D ρL μ hρL hμ ha hb hab
  rw [(facts fmt D ρL μ hρL hμ hEL r hr a ha).1, (facts fmt D ρL μ hρL hμ hEL r hr b hb).1] at this
  exact_mod_cast this

end Dev.Thr
end BudgetedAuctionLearning.Robustness
end

section
open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval NNReal ENNReal Topology

namespace BudgetedAuctionLearning.Robustness
namespace Dev.Cert
open Dev.C

lemma payL_next_nonneg (fmt : AuctionFormat) (ρL η lam : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hlam : 0 ≤ lam) (b : ℝ≥0) (v : ValuePair) :
    0 ≤ nextPacing ρL η lam (roundPayL fmt b v) := by
  have hp := roundPayL_le_one fmt b v
  unfold nextPacing
  have h1 : lam * roundPayL fmt b v ≤ lam := mul_le_of_le_one_right hlam hp
  have h2 : 0 ≤ η * (lam - lam * roundPayL fmt b v) := mul_nonneg hη₀.le (by linarith)
  have h3 : 0 ≤ (1 - η) * lam := mul_nonneg (by linarith) hlam
  nlinarith [mul_pos hη₀ hρL]

end Dev.Cert

open Dev.C Dev.Thr Dev.Cert in
theorem chk_smoothed_potential_certificate (fmt : AuctionFormat) (D : Measure ValuePair)
    [IsProbabilityMeasure D] (ρL η μ sig lamBar : ℝ) (hρL : 0 < ρL) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hμ : 0 ≤ μ) (hsig : 0 < sig) (hEL : 0 < meanLearnerValue D) (hlamBar : ρL ≤ lamBar)
    (hzero : dualThreshold fmt D ρL μ lamBar = 0) :
    PotentialCriterion fmt D ρL η μ (smoothedPotential fmt D ρL μ sig)
      ((lagrangianBenchmark fmt D ρL μ).toReal + μ * sig -
        η * ((ρL ^ 2 + ((lamBar - η * ρL) / (1 - η)) ^ 2) / sig) *
          (dualThreshold fmt D ρL μ 0).toReal) := by
  obtain ⟨r, hr⟩ := bench_real D fmt ρL μ hρL hμ hEL
  have F := facts fmt D ρL μ hρL hμ hEL r hr
  have hmono := gs_mono fmt D ρL μ hρL hμ hEL
  obtain ⟨S1, ⟨-, S2⟩, S3, S4, S5⟩ := smoothed_dual_properties fmt D ρL μ sig hρL hμ hEL hsig
  set g := gs fmt D ρL μ with hgdef
  set s := smoothedThreshold fmt D ρL μ sig with hsdef
  set G := smoothedPotential fmt D ρL μ sig with hGdef
  have hrt : (lagrangianBenchmark fmt D ρL μ).toReal = r := by rw [hr]; rfl
  have hg0t : (dualThreshold fmt D ρL μ 0).toReal = g 0 := rfl
  rw [hrt, hg0t]
  have hB0 : 0 ≤ lamBar := hρL.le.trans hlamBar
  have hg00 : g 0 ≤ 0 := (F 0 le_rfl).2.2.1
  have hs_nonpos : ∀ x, 0 ≤ x → s x ≤ 0 := fun x hx => (S2 x hx).2
  have hgzero : ∀ x, lamBar ≤ x → dualThreshold fmt D ρL μ x = 0 := by
    intro x hx
    have hx0 : 0 ≤ x := hB0.trans hx
    have h1 : g lamBar = 0 := by
      show (dualThreshold fmt D ρL μ lamBar).toReal = 0
      rw [hzero]; rfl
    have h2 : g lamBar ≤ g x := hmono hB0 hx0 hx
    have h3 := (F x hx0).2.2.1
    rw [(F x hx0).1]
    have : g x = 0 := by
      change g x ≤ 0 at h3
      linarith
    change ((g x : ℝ) : EReal) = 0
    rw [this]; rfl
  have hszero : ∀ x, lamBar ≤ x → s x = 0 := fun x hx => S3 x (hB0.trans hx) (hgzero x hx)
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable s volume a b := by
    intro a b ha hb
    refine MonotoneOn.intervalIntegrable (S1.mono fun x hx => ?_)
    exact le_trans (le_min ha hb) hx.1
  have hzint : ∀ a b : ℝ, lamBar ≤ a → lamBar ≤ b → (∫ x in a..b, s x) = 0 := by
    intro a b ha hb
    have : (∫ x in a..b, s x) = ∫ _ in a..b, (0:ℝ) :=
      intervalIntegral.integral_congr fun x hx => hszero x (le_trans (le_min ha hb) hx.1)
    simpa using this
  have hG : ∀ lam, 0 ≤ lam → G lam = -∫ x in lam..lamBar, s x := by
    intro lam hl
    show -(∫ x in Set.Ici lam, s x) = _
    congr 1
    rw [integral_Ici_eq_integral_Ioi]
    rcases le_total lam lamBar with h | h
    · rw [intervalIntegral.integral_of_le h, ← Set.Ioc_union_Ioi_eq_Ioi h]
      have hi : IntegrableOn s (Set.Ioi lamBar) :=
        (integrableOn_zero).congr_fun (fun x hx => (hszero x (le_of_lt hx)).symm) measurableSet_Ioi
      rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (hint _ _ hl hB0)) hi]
      have : (∫ x in Set.Ioi lamBar, s x) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun x hx => hszero x (le_of_lt hx)
      rw [this, add_zero]
    · rw [hzint lam lamBar h le_rfl]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hszero x (le_trans h (le_of_lt hx))
  have hGdiff : ∀ a b, 0 ≤ a → 0 ≤ b → G b - G a = ∫ x in a..b, s x := by
    intro a b ha hb
    rw [hG a ha, hG b hb]
    have := intervalIntegral.integral_add_adjacent_intervals (hint _ _ ha hb) (hint _ _ hb hB0)
    linarith
  have hGanti : ∀ a b, 0 ≤ a → a ≤ b → G b ≤ G a := by
    intro a b ha hab
    have hb : 0 ≤ b := ha.trans hab
    have h1 := hGdiff a b ha hb
    have h2 : (∫ x in a..b, s x) ≤ ∫ _ in a..b, (0:ℝ) :=
      intervalIntegral.integral_mono_on hab (hint _ _ ha hb) intervalIntegrable_const
        (fun x hx => hs_nonpos x (ha.trans hx.1))
    rw [intervalIntegral.integral_zero] at h2
    linarith
  have hGnn : ∀ lam, 0 ≤ lam → 0 ≤ G lam := by
    intro lam hl
    show 0 ≤ -(∫ x in Set.Ici lam, s x)
    rw [neg_nonneg]
    exact setIntegral_nonpos measurableSet_Ici fun x hx => hs_nonpos x (le_trans hl hx)
  have hGm : Measurable (fun x : Set.Ici (0 : ℝ) => G x) := by
    have : Antitone (fun x : Set.Ici (0 : ℝ) => G x) := fun a b hab => hGanti a.1 b.1 a.2 hab
    exact this.measurable
  refine ⟨hGm, hGnn, fun lam hlam => ?_⟩
  set Λ := (lamBar - η * ρL) / (1 - η) with hΛ
  have h1η : 0 < 1 - η := by linarith
  have hΛge : lamBar ≤ Λ := by
    rw [hΛ, le_div_iff₀ h1η]
    nlinarith [mul_le_mul_of_nonneg_left hlamBar hη₀.le]
  -- the increment of `G`
  have hincr : ∀ ε, 0 ≤ lam + ε →
      G (lam + ε) - G lam ≤ ε * s lam - ε ^ 2 / sig * g (lam - max (-ε) 0) := by
    intro ε he
    rw [hGdiff lam (lam + ε) hlam he]
    rcases le_total 0 ε with h | h
    · rw [max_eq_right (by linarith : -ε ≤ 0), sub_zero]
      have u1 : (∫ x in lam..(lam + ε), s x) ≤ ε * s (lam + ε) := by
        have : (∫ x in lam..(lam + ε), s x) ≤ ∫ _ in lam..(lam + ε), s (lam + ε) :=
          intervalIntegral.integral_mono_on (by linarith) (hint _ _ hlam he) intervalIntegrable_const
            (fun x hx => S1 (le_trans hlam hx.1) he hx.2)
        rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
        exact this
      have u2 := (S5 lam ε hlam h).2
      change s (lam + ε) - s lam ≤ -(ε / sig) * g lam at u2
      have u3 := mul_le_mul_of_nonneg_left u2 h
      have e : ε * (-(ε / sig) * g lam) = -(ε ^ 2 / sig * g lam) := by ring
      linarith
    · rw [max_eq_left (by linarith : 0 ≤ -ε), sub_neg_eq_add]
      have u1 : (-ε) * s (lam + ε) ≤ ∫ x in (lam + ε)..lam, s x := by
        have : (∫ _ in (lam + ε)..lam, s (lam + ε)) ≤ ∫ x in (lam + ε)..lam, s x :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hint _ _ he hlam)
            (fun x hx => S1 he (le_trans he hx.1) hx.1)
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        have e : lam - (lam + ε) = -ε := by ring
        rwa [e] at this
      rw [intervalIntegral.integral_symm]
      have u2 := (S5 (lam + ε) (-ε) he (by linarith)).2
      rw [add_neg_cancel_right] at u2
      change s lam - s (lam + ε) ≤ -(-ε / sig) * g (lam + ε) at u2
      have u3 := mul_le_mul_of_nonpos_left u2 h
      have e : ε * (-(-ε / sig) * g (lam + ε)) = ε ^ 2 / sig * g (lam + ε) := by ring
      linarith
  have hpt : ∀ (b : ℝ≥0) (v : ValuePair), G (nextPacing ρL η lam (roundPayL fmt b v)) - G lam ≤
      η * (ρL - lam * roundPayL fmt b v) * s lam + η ^ 2 * ((ρL ^ 2 + Λ ^ 2) / sig) * (-(g 0)) := by
    intro b v
    set p := roundPayL fmt b v with hp
    have hp0 : 0 ≤ p := roundPayL_nonneg _ _ _
    have hp1 : p ≤ 1 := roundPayL_le_one _ _ _
    set ε := η * (ρL - lam * p) with hε
    have hnext : nextPacing ρL η lam p = lam + ε := rfl
    have hnn : 0 ≤ lam + ε := by
      rw [← hnext]; exact payL_next_nonneg fmt ρL η lam hρL hη₀ hη₁ hlam b v
    rw [hnext]
    refine (hincr ε hnn).trans ?_
    set m := lam - max (-ε) 0 with hm
    have hm0 : 0 ≤ m := by
      rcases le_total 0 ε with h | h
      · rw [hm, max_eq_right (by linarith : -ε ≤ 0)]; linarith
      · rw [hm, max_eq_left (by linarith : 0 ≤ -ε)]; linarith
    have hgm0 : g 0 ≤ g m := (F m hm0).2.1
    have hgm : g m ≤ 0 := (F m hm0).2.2.1
    have hrest : -(ε ^ 2 / sig * g m) ≤ η ^ 2 * ((ρL ^ 2 + Λ ^ 2) / sig) * (-(g 0)) := by
      have hrhs : 0 ≤ η ^ 2 * ((ρL ^ 2 + Λ ^ 2) / sig) * (-(g 0)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) hsig.le)) (by linarith)
      rcases le_or_gt lamBar m with hcase | hcase
      · have : g m = 0 := by
          show (dualThreshold fmt D ρL μ m).toReal = 0
          rw [hgzero m hcase]; rfl
        rw [this, mul_zero, neg_zero]; exact hrhs
      · have hlΛ : lam ≤ Λ := by
          rcases le_total lam ρL with h | h
          · have : max (-ε) 0 = 0 := by
              refine max_eq_right ?_
              have : lam * p ≤ lam := mul_le_of_le_one_right hlam hp1
              have : 0 ≤ ε := mul_nonneg hη₀.le (by linarith)
              linarith
            rw [hm, this, sub_zero] at hcase
            exact hcase.le.trans hΛge
          · have : max (-ε) 0 ≤ η * (lam - ρL) := by
              refine max_le ?_ (mul_nonneg hη₀.le (by linarith))
              have h1 : lam * p ≤ lam := mul_le_of_le_one_right hlam hp1
              have h2 := mul_le_mul_of_nonneg_left h1 hη₀.le
              rw [hε]; nlinarith
            rw [hm] at hcase
            rw [hΛ, le_div_iff₀ h1η]
            nlinarith
        have hsq : ε ^ 2 ≤ η ^ 2 * (ρL ^ 2 + Λ ^ 2) := by
          have h1 : 0 ≤ lam * p := mul_nonneg hlam hp0
          have h2 : lam * p ≤ Λ := (mul_le_of_le_one_right hlam hp1).trans hlΛ
          have h3 : (ρL - lam * p) ^ 2 ≤ ρL ^ 2 + Λ ^ 2 := by
            have h4 : (lam * p) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ h1 h2 2
            nlinarith [mul_nonneg hρL.le h1]
          rw [hε, mul_pow]
          exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        have h5 : ε ^ 2 * (-(g m)) ≤ (η ^ 2 * (ρL ^ 2 + Λ ^ 2)) * (-(g 0)) :=
          mul_le_mul hsq (by linarith) (by linarith) (by positivity)
        have h6 := div_le_div_of_nonneg_right h5 hsig.le
        have e1 : -(ε ^ 2 / sig * g m) = ε ^ 2 * (-(g m)) / sig := by ring
        have e2 : η ^ 2 * ((ρL ^ 2 + Λ ^ 2) / sig) * (-(g 0)) =
            η ^ 2 * (ρL ^ 2 + Λ ^ 2) * (-(g 0)) / sig := by ring
        rw [e1, e2]; exact h6
    linarith
  refine iSup_le fun a => ?_
  -- cap the bid at `2`
  have h2 : (1 : ℝ) < ((2 : ℝ≥0) : ℝ) := by norm_num
  have htr : potentialStep fmt D ρL η μ G lam a ≤ potentialStep fmt D ρL η μ G lam (trunc 2 a) := by
    have hL : ∀ v : ValuePair, roundPayL fmt ((trunc 2 a).toFun v.2) v = roundPayL fmt (a.toFun v.2) v :=
      fun v => roundPayL_min fmt h2 v
    unfold potentialStep
    simp only [hL, expValue_trunc D h2]
    refine add_le_add (EReal.sub_le_sub le_rfl ?_) le_rfl
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2
      (mul_le_mul le_rfl (expPayO_trunc_le D fmt h2 a) zero_le zero_le)
  refine htr.trans ?_
  have ha : Bdd 2 (trunc 2 a) := by
    have := bdd_trunc 2 a
    simpa using this
  generalize trunc 2 a = b at ha ⊢
  set nx : ValuePair → ℝ := fun v => nextPacing ρL η lam (roundPayL fmt (b.toFun v.2) v) with hnx
  have hnx0 : ∀ v, 0 ≤ nx v := fun v => payL_next_nonneg fmt ρL η lam hρL hη₀ hη₁ hlam _ v
  have hnxm : Measurable nx := by
    rw [hnx]
    unfold nextPacing
    exact measurable_const.add (measurable_const.mul (measurable_const.sub
      (measurable_const.mul ((meas_roundPayL fmt).comp (meas_fv b)))))
  have hGnx : Measurable (fun v => G (nx v)) :=
    hGm.comp (hnxm.subtype_mk (h := hnx0))
  have hGint : Integrable (fun v => G (nx v)) D :=
    int_bdd D hGnx (M := G 0) (fun v => hGnn _ (hnx0 v)) (fun v => hGanti 0 _ le_rfl (hnx0 v))
  have hlint : (∫⁻ v, ENNReal.ofReal (G (nx v)) ∂D) = ENNReal.ofReal (∫ v, G (nx v) ∂D) :=
    (ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall fun v => hGnn _ (hnx0 v))).symm
  have hKnn : 0 ≤ ∫ v, G (nx v) ∂D := integral_nonneg fun v => hGnn _ (hnx0 v)
  set K := ∫ v, G (nx v) ∂D with hK
  have hstep : potentialStep fmt D ρL η μ G lam b =
      ((U D b - μ * lam * Q fmt D b + η⁻¹ * (K - G lam) : ℝ) : EReal) := by
    have hm : 0 ≤ μ * lam := mul_nonneg hμ hlam
    unfold potentialStep
    change (((expValue D b : ℝ≥0∞) : EReal) - ((ENNReal.ofReal (μ * lam) * expPayO fmt D b : ℝ≥0∞) : EReal))
      + ((η⁻¹ : ℝ) : EReal) * (((∫⁻ v, ENNReal.ofReal (G (nx v)) ∂D : ℝ≥0∞) : EReal) - ((G lam : ℝ) : EReal)) = _
    rw [hlint, expValue_eq, expPayO_eq D fmt one_le_two ha, ← ENNReal.ofReal_mul hm,
      EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
      max_eq_left (U_nonneg D b), max_eq_left (mul_nonneg hm (Q_nonneg D fmt b)), max_eq_left hKnn,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_add]
  rw [hstep, EReal.coe_le_coe_iff]
  -- expectation of the increment
  set c := η ^ 2 * ((ρL ^ 2 + Λ ^ 2) / sig) * (-(g 0)) with hc
  have hEinc : K - G lam ≤ η * (ρL - lam * P fmt D b) * s lam + c := by
    have hPi := int_P D fmt b
    have hf : Integrable (fun v => η * (ρL - lam * roundPayL fmt (b.toFun v.2) v) * s lam) D :=
      ((((integrable_const ρL).sub (hPi.const_mul lam)).const_mul η).mul_const (s lam))
    have h1 : (∫ v, (G (nx v) - G lam) ∂D) ≤
        ∫ v, (η * (ρL - lam * roundPayL fmt (b.toFun v.2) v) * s lam + c) ∂D :=
      integral_mono (hGint.sub (integrable_const _)) (hf.add (integrable_const _))
        (fun v => hpt (b.toFun v.2) v)
    have h2 : (∫ v, (η * (ρL - lam * roundPayL fmt (b.toFun v.2) v) * s lam + c) ∂D) =
        η * (ρL - lam * P fmt D b) * s lam + c := by
      have h3 : (∫ v, (ρL - lam * roundPayL fmt (b.toFun v.2) v) ∂D) = ρL - lam * P fmt D b := by
        rw [integral_sub (integrable_const ρL) (hPi.const_mul lam), integral_const_mul]
        simp [P]
      rw [integral_add hf (integrable_const _), integral_mul_const, integral_const_mul, h3]
      simp
    rw [integral_sub hGint (integrable_const _), h2] at h1
    simpa using h1
  have hdual : obj fmt D ρL μ lam (s lam) b ≤ r + μ * sig := by
    have h := S4 lam hlam
    rw [hr, ← EReal.coe_add] at h
    have := (dual_le D fmt ρL μ lam (s lam) (mul_nonneg hμ hlam) one_lt_two _).1 h b ha
    exact_mod_cast this
  have h3 := mul_le_mul_of_nonneg_left hEinc (inv_nonneg.2 hη₀.le)
  have e : η⁻¹ * (η * (ρL - lam * P fmt D b) * s lam + c) =
      s lam * (ρL - lam * P fmt D b) - η * ((ρL ^ 2 + Λ ^ 2) / sig) * g 0 := by
    rw [hc]; field_simp; ring
  unfold obj at hdual
  linarith

end BudgetedAuctionLearning.Robustness
end
theorem solution : type_of% @BudgetedAuctionLearning.Robustness.chk_smoothed_potential_certificate := @BudgetedAuctionLearning.Robustness.chk_smoothed_potential_certificate
