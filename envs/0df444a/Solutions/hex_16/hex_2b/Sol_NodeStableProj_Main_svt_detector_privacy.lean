-- Prove2me | solution 1 for NodeStableProj.Main.svt_detector_privacy
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:03:50.681513+00:00
-- url     : https://prove2.me/submissions/ce3cd50a-b586-4538-a0dd-045733b8e9d1

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent

section
open MeasureTheory Set

namespace NodeStableProj.Dev.Lap
open PrivLearn.Generic

lemma lap_Ici (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Ici t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  unfold laplace
  rw [withDensity_apply _ measurableSet_Ici]
  have e : ∀ x ∈ Ici t, ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b)) =
      ENNReal.ofReal (Real.exp ((-(1/b)) * x) / (2 * b)) := by
    intro x hx
    rw [abs_of_nonneg (ht.trans hx)]; ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ici e]
  have hneg : -(1/b) < 0 := by rw [neg_lt_zero]; positivity
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_exp_mul_Ioi hneg]
    congr 1
    have : (-(1/b)) * t = -t / b := by ring
    rw [this]
    field_simp
  · exact (integrableOn_exp_mul_Ioi hneg t).div_const _
  · exact Filter.Eventually.of_forall fun x => by positivity

lemma lap_Iic (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    laplace b (Iic (-t)) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
  rw [← lap_Ici b t hb ht]
  unfold laplace
  rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Ici]
  have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x => ENNReal.ofReal (Real.exp (-|x| / b) / (2 * b))) (Ici t)
  simp only [abs_neg] at this
  rw [← this]
  congr 2
  ext x; simp

lemma lap_prob (b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (laplace b) := by
  constructor
  have h1 : (Iio (0:ℝ)) ∪ Ici 0 = univ := Iio_union_Ici
  rw [← h1, measure_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
  have h2 : laplace b (Iio 0) = laplace b (Iic (-0)) := by
    rw [neg_zero]
    have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
    exact measure_congr Iio_ae_eq_Iic
  rw [h2, lap_Iic b 0 hb le_rfl, lap_Ici b 0 hb le_rfl, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  simp
  norm_num

end NodeStableProj.Dev.Lap
end

section
open MeasureTheory Set
open NodeStableProj.Main PrivLearn.Generic
open scoped ENNReal

namespace NodeStableProj.Dev.SVT

/-! ### Law of `lapInv` -/

lemma measurable_lapInv (b : ℝ) : Measurable (fun u : unitInterval => lapInv b u) := by
  unfold lapInv
  refine Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const) ?_ ?_
  · exact (Real.measurable_log.comp (measurable_subtype_coe.const_mul 2)).const_mul b
  · exact ((Real.measurable_log.comp
      ((measurable_subtype_coe.const_sub 1).const_mul 2)).const_mul b).neg

lemma lap_cdf (b t : ℝ) (hb : 0 < b) :
    laplace b (Iic t) = ENNReal.ofReal
      (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
  have := NodeStableProj.Dev.Lap.lap_prob b hb
  split_ifs with h
  · have h1 := NodeStableProj.Dev.Lap.lap_Iic b (-t) hb (by linarith)
    simpa using h1
  · have ht : 0 ≤ t := not_lt.1 h
    have h1 : laplace b (Ioi t) = ENNReal.ofReal (Real.exp (-t / b) / 2) := by
      have : NullSingletonClass (laplace b) := by unfold laplace; infer_instance
      rw [measure_congr Ioi_ae_eq_Ici]
      exact NodeStableProj.Dev.Lap.lap_Ici b t hb ht
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, h1,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]

lemma lapInv_le_iff (b t u : ℝ) (hb : 0 < b) (h0 : 0 < u) (h1 : u < 1) :
    lapInv b u ≤ t ↔
      u ≤ (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) := by
  have key1 : u < 1 / 2 → (lapInv b u ≤ t ↔ u ≤ Real.exp (t / b) / 2) := by
    intro h
    have e : b * Real.log (2 * u) ≤ t ↔ Real.log (2 * u) ≤ t / b := by
      rw [le_div_iff₀ hb, mul_comm]
    rw [lapInv, if_pos h, e, Real.log_le_iff_le_exp (by linarith)]
    constructor <;> intro <;> linarith
  have key2 : ¬ u < 1 / 2 → (lapInv b u ≤ t ↔ u ≤ 1 - Real.exp (-t / b) / 2) := by
    intro h
    have e : -(b * Real.log (2 * (1 - u))) ≤ t ↔ -t / b ≤ Real.log (2 * (1 - u)) := by
      rw [div_le_iff₀ hb]
      constructor <;> intro <;> nlinarith
    rw [lapInv, if_neg h, e, Real.le_log_iff_exp_le (by linarith)]
    constructor <;> intro <;> linarith
  split_ifs with ht
  · have he : Real.exp (t / b) < 1 := by
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos ht hb
    by_cases h : u < 1 / 2
    · exact key1 h
    · rw [key2 h]
      have : 1 < Real.exp (-t / b) := by
        rw [Real.one_lt_exp_iff]; exact div_pos (by linarith) hb
      constructor <;> intro <;> linarith [not_lt.1 h]
  · have he : Real.exp (-t / b) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) hb.le
    by_cases h : u < 1 / 2
    · rw [key1 h]
      have : 1 ≤ Real.exp (t / b) := by
        rw [Real.one_le_exp_iff]; exact div_nonneg (not_lt.1 ht) hb.le
      constructor <;> intro <;> linarith
    · exact key2 h

lemma map_lapInv (b : ℝ) (hb : 0 < b) :
    (volume : Measure unitInterval).map (fun u : unitInterval => lapInv b u) = laplace b := by
  have := NodeStableProj.Dev.Lap.lap_prob b hb
  have hp : IsProbabilityMeasure ((volume : Measure unitInterval).map (fun u : unitInterval => lapInv b u)) :=
    Measure.isProbabilityMeasure_map (measurable_lapInv b).aemeasurable
  refine Measure.ext_of_Iic _ _ (fun t => ?_)
  rw [Measure.map_apply (measurable_lapInv b) measurableSet_Iic, lap_cdf b t hb]
  set F := (if t < 0 then Real.exp (t / b) / 2 else 1 - Real.exp (-t / b) / 2) with hF
  have hF01 : 0 ≤ F ∧ F ≤ 1 := by
    rw [hF]
    split_ifs with ht
    · have : Real.exp (t / b) < 1 := by
        rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos ht hb
      constructor
      · positivity
      · linarith
    · have : Real.exp (-t / b) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 ht]) hb.le
      have := Real.exp_pos (-t / b)
      constructor <;> linarith
  have hae : ((fun u : unitInterval => lapInv b u) ⁻¹' Iic t : Set unitInterval)
      =ᵐ[volume] (Iic (⟨F, hF01⟩ : unitInterval) : Set unitInterval) := by
    have h0 : ∀ᵐ u : unitInterval ∂volume, u ≠ 0 := by
      simp [ae_iff, measure_singleton]
    have h1 : ∀ᵐ u : unitInterval ∂volume, u ≠ 1 := by
      simp [ae_iff, measure_singleton]
    filter_upwards [h0, h1] with u hu0 hu1
    have a : (0:ℝ) < u := lt_of_le_of_ne u.2.1 (fun h => hu0 (Subtype.ext h.symm))
    have c : (u:ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => hu1 (Subtype.ext h))
    exact propext (lapInv_le_iff b t u hb a c)
  rw [measure_congr hae, unitInterval.volume_Iic]

/-! ### Shifting a product of Laplace laws -/

lemma lap_shift (b c : ℝ) (hb : 0 < b) :
    laplace b ≤ ENNReal.ofReal (Real.exp (|c| / b)) • (laplace b).map (fun x => x + c) := by
  refine Measure.le_iff.2 (fun A hA => ?_)
  have hm : Measurable (fun x : ℝ => x + c) := measurable_id.add_const c
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hm hA]
  unfold laplace
  rw [withDensity_apply _ hA, withDensity_apply _ (hm hA)]
  have htr := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding
    (fun x => ENNReal.ofReal (Real.exp (-|x - c| / b) / (2 * b))) A
  simp only [add_sub_cancel_right] at htr
  rw [htr, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono (fun x => ?_)
  change _ ≤ _ * _
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hb.le
  have := abs_sub x c
  linarith

lemma pi_le : ∀ (n : ℕ) (μ ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (K : Fin n → ℝ≥0∞), (∀ i, K i ≠ ⊤) →
    (∀ i, μ i ≤ K i • ν i) → Measure.pi μ ≤ (∏ i, K i) • Measure.pi ν := by
  intro n
  induction n with
  | zero =>
    intro μ ν _ _ K _ _
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
    simp
  | succ n ih =>
    intro μ ν _ _ K hK h
    have h1 := ih (fun j => μ (Fin.succAbove 0 j)) (fun j => ν (Fin.succAbove 0 j))
      (fun j => K (Fin.succAbove 0 j)) (fun j => hK _) (fun j => h _)
    have e1 := (measurePreserving_piFinSuccAbove μ 0).symm
    have e2 := (measurePreserving_piFinSuccAbove ν 0).symm
    rw [← e1.map_eq, ← e2.map_eq, Fin.prod_univ_succAbove K 0, ← Measure.map_smul]
    refine Measure.map_mono ?_ (MeasurableEquiv.measurable _)
    refine Measure.le_iff.2 (fun A hA => ?_)
    rw [Measure.smul_apply, smul_eq_mul, Measure.prod_apply hA, Measure.prod_apply hA]
    have hP : (∏ j, K (Fin.succAbove 0 j)) ≠ ⊤ := ENNReal.prod_ne_top (fun j _ => hK _)
    calc ∫⁻ x, Measure.pi (fun j => μ (Fin.succAbove 0 j)) (Prod.mk x ⁻¹' A) ∂μ 0
        ≤ ∫⁻ x, (∏ j, K (Fin.succAbove 0 j)) *
            Measure.pi (fun j => ν (Fin.succAbove 0 j)) (Prod.mk x ⁻¹' A) ∂μ 0 :=
          lintegral_mono (fun x => by
            have := h1 (Prod.mk x ⁻¹' A)
            simpa using this)
      _ = (∏ j, K (Fin.succAbove 0 j)) *
            ∫⁻ x, Measure.pi (fun j => ν (Fin.succAbove 0 j)) (Prod.mk x ⁻¹' A) ∂μ 0 :=
          lintegral_const_mul' _ _ hP
      _ ≤ (∏ j, K (Fin.succAbove 0 j)) *
            (K 0 * ∫⁻ x, Measure.pi (fun j => ν (Fin.succAbove 0 j)) (Prod.mk x ⁻¹' A) ∂ν 0) := by
          gcongr
          refine (lintegral_mono' (h 0) le_rfl).trans ?_
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = _ := by ring

lemma pi_lap_shift {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (d : Fin n → ℝ)
    (E E' : Set (Fin n → ℝ)) (hE : MeasurableSet E) (h : ∀ x ∈ E', x + d ∈ E)
    (E0 : Set (Fin n → ℝ)) (hE0 : MeasurableSet E0) (h0 : ∀ x ∈ E0, x + d ∈ E) :
    Measure.pi (fun i => laplace (s i)) E0 ≤
      ENNReal.ofReal (Real.exp (∑ i, |d i| / s i)) * Measure.pi (fun i => laplace (s i)) E := by
  have : ∀ i, IsProbabilityMeasure (laplace (s i)) :=
    fun i => NodeStableProj.Dev.Lap.lap_prob _ (hs i)
  have hm : ∀ i, Measurable (fun x : ℝ => x + (- d i)) := fun i => measurable_id.add_const _
  have : ∀ i, IsProbabilityMeasure ((laplace (s i)).map (fun x => x + (- d i))) :=
    fun i => Measure.isProbabilityMeasure_map (hm i).aemeasurable
  have h1 := pi_le n (fun i => laplace (s i))
    (fun i => (laplace (s i)).map (fun x => x + (- d i)))
    (fun i => ENNReal.ofReal (Real.exp (|- d i| / s i))) (fun _ => ENNReal.ofReal_ne_top)
    (fun i => lap_shift _ _ (hs i))
  rw [← Measure.pi_map_pi (fun i => (hm i).aemeasurable)] at h1
  have h2 := h1 E0
  have hM : Measurable (fun (x : Fin n → ℝ) i => x i + -d i) :=
    measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i)
  rw [Measure.smul_apply, smul_eq_mul] at h2
  erw [Measure.map_apply hM hE0] at h2
  refine h2.trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum]
  simp only [abs_neg]
  gcongr
  intro x hx
  have := h0 _ hx
  have e : (fun i => x i + -d i) + d = x := by
    funext i; simp
  rwa [e] at this

/-! ### Marginals of the tape -/

noncomputable def scale (εt : ℝ) (k : ℕ) : ℝ := if k = 0 then 2 / εt else 4 / εt

lemma scale_pos (εt : ℝ) (h : 0 < εt) (k : ℕ) : 0 < scale εt k := by
  unfold scale; split_ifs <;> positivity

noncomputable def noise (εt : ℝ) (n : ℕ) (ω : ℕ → unitInterval) : Fin n → ℝ :=
  fun i => lapInv (scale εt i) (ω i)

lemma measurable_noise (εt : ℝ) (n : ℕ) : Measurable (noise εt n) :=
  measurable_pi_lambda _ fun i => (measurable_lapInv _).comp (measurable_pi_apply _)

instance : IsProbabilityMeasure tapeLaw := by unfold tapeLaw; infer_instance

lemma map_noise (εt : ℝ) (h : 0 < εt) (n : ℕ) :
    tapeLaw.map (noise εt n) = Measure.pi (fun i : Fin n => laplace (scale εt i)) := by
  have hr : tapeLaw.map (fun ω (i : Fin n) => ω i) =
      Measure.pi (fun _ : Fin n => (volume : Measure unitInterval)) := by
    refine (Measure.pi_eq (fun t ht => ?_)).symm
    have hm : Measurable (fun (ω : ℕ → unitInterval) (i : Fin n) => ω i) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [Measure.map_apply hm (MeasurableSet.univ_pi ht)]
    let u : ℕ → Set unitInterval := fun k => if hk : k < n then t ⟨k, hk⟩ else univ
    have e : (fun (ω : ℕ → unitInterval) (i : Fin n) => ω i) ⁻¹' (univ.pi t) =
        Set.pi (Finset.range n) u := by
      ext ω
      simp only [mem_preimage, mem_univ_pi, Set.mem_pi, Finset.coe_range, mem_Iio]
      constructor
      · intro H k hk
        simp only [u, dif_pos hk]
        exact H ⟨k, hk⟩ (mem_univ _)
      · intro H i _
        have := H i i.2
        simpa [u, i.2] using this
    rw [e, tapeLaw, Measure.infinitePi_pi]
    · rw [← Fin.prod_univ_eq_prod_range (fun k => (volume : Measure unitInterval) (u k))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [u, i.2]
    · intro k hk
      simp only [u, dif_pos (Finset.mem_range.1 hk)]
      exact ht _
  have hm : ∀ i : Fin n, Measurable (fun u : unitInterval => lapInv (scale εt i) u) :=
    fun i => measurable_lapInv _
  have : ∀ i : Fin n, IsProbabilityMeasure
      ((volume : Measure unitInterval).map (fun u : unitInterval => lapInv (scale εt i) u)) :=
    fun i => Measure.isProbabilityMeasure_map (hm i).aemeasurable
  have e : noise εt n = (fun (x : Fin n → unitInterval) (i : Fin n) => lapInv (scale εt i) (x i)) ∘
      (fun ω (i : Fin n) => ω i) := rfl
  have hg : Measurable (fun (x : Fin n → unitInterval) (i : Fin n) => lapInv (scale εt i) (x i)) :=
    measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i)
  have hf : Measurable (fun (ω : ℕ → unitInterval) (i : Fin n) => ω i) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply _
  rw [e, ← Measure.map_map hg hf, hr, Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  congr 1
  funext i
  exact map_lapInv _ (scale_pos εt h _)

/-! ### The events -/

def P (a : ℕ → ℝ) (l : ℕ) : ℝ := ∑ i ∈ Finset.range (l + 1), a i

def get {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ := if h : k < n then x ⟨k, h⟩ else 0

def C (τ : ℝ) {n : ℕ} (a : ℕ → ℝ) (x : Fin n → ℝ) (l : ℕ) : Prop :=
  τ + get x 0 < P a l + get x (l + 1)

def E (τ : ℝ) (T : ℕ) (a : ℕ → ℝ) (r : ℕ) : Set (Fin (T + 1) → ℝ) :=
  {x | (∀ l < r, ¬ C τ a x l) ∧ (r < T → C τ a x r)}

lemma measurable_get {n : ℕ} (k : ℕ) : Measurable (fun x : Fin n → ℝ => get x k) := by
  unfold get
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

lemma measurableSet_C (τ : ℝ) {n : ℕ} (a : ℕ → ℝ) (l : ℕ) :
    MeasurableSet {x : Fin n → ℝ | C τ a x l} :=
  measurableSet_lt ((measurable_get 0).const_add τ) ((measurable_get _).const_add _)

lemma measurableSet_E (τ : ℝ) (T : ℕ) (a : ℕ → ℝ) (r : ℕ) : MeasurableSet (E τ T a r) := by
  unfold E
  rw [setOf_and]
  refine MeasurableSet.inter ?_ ?_
  · simp only [setOf_forall]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => (measurableSet_C τ a l).compl
  · by_cases h : r < T
    · simpa [h] using measurableSet_C τ (n := T + 1) a r
    · simp [h]

lemma E_le (τ εt : ℝ) (hε : 0 < εt) (T : ℕ) (a a' : ℕ → ℝ) (i : ℕ) (δ : ℝ) (hδ : |δ| ≤ 1)
    (hP : ∀ l < T, P a' l = P a l + if i ≤ l then δ else 0) (r : ℕ) (hr : r ≤ T) :
    Measure.pi (fun j : Fin (T + 1) => laplace (scale εt j)) (E τ T a r) ≤
      ENNReal.ofReal (Real.exp εt) *
        Measure.pi (fun j : Fin (T + 1) => laplace (scale εt j)) (E τ T a' r) := by
  obtain ⟨dη, dr, hdη, hdr, hmain⟩ : ∃ dη dr : ℝ, |dη| ≤ 1 ∧ |dr| ≤ 1 ∧
      (∀ l < T, l < r → P a' l - P a l ≤ dη) ∧ (r < T → dη ≤ P a' r - P a r + dr) := by
    by_cases h : 0 ≤ δ
    · refine ⟨δ, δ, hδ, hδ, ?_, ?_⟩
      · intro l hl _
        rw [hP l hl]; split_ifs <;> linarith
      · intro hrT
        rw [hP r hrT]; split_ifs <;> linarith
    · refine ⟨0, -δ, by simp, by rwa [abs_neg], ?_, ?_⟩
      · intro l hl _
        rw [hP l hl]; split_ifs <;> linarith
      · intro hrT
        rw [hP r hrT]; split_ifs <;> linarith
  let d : Fin (T + 1) → ℝ := fun j =>
    (if (j : ℕ) = 0 then dη else 0) + (if (j : ℕ) = r + 1 then dr else 0)
  have hget : ∀ (x : Fin (T + 1) → ℝ) (k : ℕ), k < T + 1 →
      get (x + d) k = get x k + ((if k = 0 then dη else 0) + (if k = r + 1 then dr else 0)) := by
    intro x k hk
    simp [get, hk, d]
  have hsub : ∀ x ∈ E τ T a r, x + d ∈ E τ T a' r := by
    rintro x ⟨h1, h2⟩
    constructor
    · intro l hl hC
      have hlT : l < T := lt_of_lt_of_le hl hr
      have := h1 l hl
      unfold C at this hC
      rw [hget x 0 (by omega), hget x (l + 1) (by omega)] at hC
      have e1 : ¬ (0 = r + 1) := by omega
      have e2 : ¬ (l + 1 = r + 1) := by omega
      simp only [if_true, if_neg e1, if_neg e2, Nat.succ_ne_zero, if_false] at hC
      have := hmain.1 l hlT hl
      apply h1 l hl
      unfold C
      linarith
    · intro hrT
      have := h2 hrT
      unfold C at this ⊢
      rw [hget x 0 (by omega), hget x (r + 1) (by omega)]
      have e1 : ¬ (0 = r + 1) := by omega
      simp only [if_true, if_neg e1, Nat.succ_ne_zero, if_false]
      have := hmain.2 hrT
      linarith
  refine (pi_lap_shift (fun j : Fin (T + 1) => scale εt j) (fun j => scale_pos εt hε _) d
    (E τ T a' r) (E τ T a r) (measurableSet_E _ _ _ _) hsub (E τ T a r)
    (measurableSet_E _ _ _ _) hsub).trans ?_
  gcongr
  have hb : ∀ j : Fin (T + 1), |d j| / scale εt j ≤
      (if j = 0 then εt / 2 else 0) + (if (j : ℕ) = r + 1 then εt / 4 else 0) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      have e1 : ¬ (0 = r + 1) := by omega
      have e0 : d 0 = dη := by
        change (if 0 = 0 then dη else 0) + (if 0 = r + 1 then dr else 0) = dη
        simp [e1]
      have es : scale εt ((0 : Fin (T + 1)) : ℕ) = 2 / εt := rfl
      have e3 : ¬ (((0 : Fin (T + 1)) : ℕ) = r + 1) := e1
      rw [e0, es, if_neg e3, add_zero, div_le_iff₀ (by positivity)]
      simp only [if_true]
      have : εt / 2 * (2 / εt) = 1 := by field_simp
      linarith
    · have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      simp only [d, scale, if_neg hj, if_neg hj', zero_add]
      split_ifs
      · rw [div_le_iff₀ (by positivity)]
        have : εt / 4 * (4 / εt) = 1 := by field_simp
        linarith
      · simp
  refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : Fin (T + 1))]
  simp only [Finset.mem_univ, if_true]
  have : ∑ j : Fin (T + 1), (if (j : ℕ) = r + 1 then εt / 4 else 0) ≤ εt / 4 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k = r + 1 then εt / 4 else 0),
      Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · positivity
  linarith

/-! ### The SVT state -/

def Raised (τ η : ℝ) (ξ a : ℕ → ℝ) (n : ℕ) : Prop := ∃ l < n, τ + η < P a l + ξ l

lemma raised_succ (τ η : ℝ) (ξ a : ℕ → ℝ) (n : ℕ) :
    Raised τ η ξ a (n + 1) ↔ Raised τ η ξ a n ∨ τ + η < P a n + ξ n := by
  unfold Raised
  constructor
  · rintro ⟨l, hl, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h' | h'
    · exact Or.inl ⟨l, h', h⟩
    · exact Or.inr (h' ▸ h)
  · rintro (⟨l, hl, h⟩ | h)
    · exact ⟨l, by omega, h⟩
    · exact ⟨n, by omega, h⟩

lemma raised_mono (τ η : ℝ) (ξ a : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    Raised τ η ξ a m → Raised τ η ξ a n := by
  rintro ⟨l, hl, h'⟩; exact ⟨l, lt_of_lt_of_le hl h, h'⟩

lemma raised_congr (τ η : ℝ) (ξ a x : ℕ → ℝ) (n : ℕ)
    (h : ∀ l < n, ¬ Raised τ η ξ a l → x l = a l) :
    Raised τ η ξ x n ↔ Raised τ η ξ a n := by
  induction n with
  | zero => simp [Raised]
  | succ n ih =>
    have ih' := ih (fun l hl => h l (by omega))
    rw [raised_succ, raised_succ, ih']
    by_cases hr : Raised τ η ξ a n
    · simp [hr]
    · have : P x n = P a n := by
        refine Finset.sum_congr rfl (fun l hl => ?_)
        have hl' : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        exact h l (by omega) (fun hc => hr (raised_mono τ η ξ a hl' hc))
      rw [this]

noncomputable def xi (εt : ℝ) (ω : ℕ → unitInterval) (l : ℕ) : ℝ :=
  lapInv (4 / εt) (ω (l + 1))

noncomputable def eta (εt : ℝ) (ω : ℕ → unitInterval) : ℝ := lapInv (2 / εt) (ω 0)

def seq (bs : List unitInterval) (l : ℕ) : ℝ := ((bs[l]?).getD 0 : unitInterval)

lemma P_seq_append (bs : List unitInterval) (b : unitInterval) (l : ℕ) (hl : l < bs.length) :
    P (seq (bs ++ [b])) l = P (seq bs) l := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have : i < bs.length := by
    have := Finset.mem_range.1 hi; omega
  simp [seq, List.getElem?_append_left this]

lemma P_seq_len (bs : List unitInterval) :
    ∑ i ∈ Finset.range bs.length, seq bs i = (bs.map fun u : unitInterval => (u : ℝ)).sum := by
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton bs b ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
    have e : ∑ i ∈ Finset.range bs.length, seq (bs ++ [b]) i
        = ∑ i ∈ Finset.range bs.length, seq bs i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp [seq, List.getElem?_append_left (Finset.mem_range.1 hi)]
    rw [e, ih]
    simp [seq]

lemma svtState_spec (τ εt : ℝ) (ω : ℕ → unitInterval) (bs : List unitInterval) :
    ((svtState τ εt ω bs).2 = true ↔
        Raised τ (eta εt ω) (xi εt ω) (seq bs) bs.length) ∧
      ((svtState τ εt ω bs).2 = false →
        (svtState τ εt ω bs).1 = (bs.map fun u : unitInterval => (u : ℝ)).sum) := by
  induction bs using List.reverseRecOn with
  | nil => simp [svtState, Raised]
  | append_singleton bs b ih =>
    have hstep : svtState τ εt ω (bs ++ [b]) =
        (if (svtState τ εt ω bs).2 then svtState τ εt ω bs
         else ((svtState τ εt ω bs).1 + (b : ℝ),
           decide (τ + lapInv (2 / εt) (ω 0) <
             (svtState τ εt ω bs).1 + (b : ℝ) + lapInv (4 / εt) (ω (1 + bs.length))))) := by
      unfold svtState
      rw [List.zipIdx_append, List.foldl_append]
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
    have hR : Raised τ (eta εt ω) (xi εt ω) (seq (bs ++ [b])) bs.length ↔
        Raised τ (eta εt ω) (xi εt ω) (seq bs) bs.length := by
      unfold Raised
      constructor
      · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rwa [P_seq_append bs b l hl] at h⟩
      · rintro ⟨l, hl, h⟩; exact ⟨l, hl, by rwa [P_seq_append bs b l hl]⟩
    rw [List.length_append, List.length_singleton, raised_succ, hR, hstep]
    by_cases hf : (svtState τ εt ω bs).2 = true
    · rw [if_pos hf]
      refine ⟨?_, ?_⟩
      · simp [hf, ih.1.1 hf]
      · intro h; rw [hf] at h; exact absurd h (by decide)
    · rw [if_neg hf]
      have hf' : (svtState τ εt ω bs).2 = false := by simpa using hf
      have hc := ih.2 hf'
      have hP : P (seq (bs ++ [b])) bs.length = (svtState τ εt ω bs).1 + (b : ℝ) := by
        have := P_seq_len (bs ++ [b])
        rw [List.length_append, List.length_singleton] at this
        unfold P
        rw [this, hc]
        simp
      have hnr : ¬ Raised τ (eta εt ω) (xi εt ω) (seq bs) bs.length := fun h => hf (ih.1.2 h)
      refine ⟨?_, ?_⟩
      · rw [decide_eq_true_eq, or_iff_right hnr, hP]
        unfold eta xi
        rw [Nat.add_comm 1]
      · intro _
        simp [hc]

/-! ### The execution -/

section Exec

variable {Z : Type} (τ εt : ℝ) (A : Adversary Unit unitInterval Bool Z)

def q (ωA : ℕ → unitInterval) (t : ℕ) : unitInterval × unitInterval × Unit :=
  A.query ωA (List.replicate t false)

def inp (b : Bool) (m0 m1 : unitInterval) : unitInterval := if b then m1 else m0

def stream (b : Bool) (ωA : ℕ → unitInterval) (t : ℕ) : ℝ :=
  (inp b (q A ωA t).1 (q A ωA t).2.1 : ℝ)

open Classical in
lemma exec_spec (b : Bool) (ωA : ℕ → unitInterval) (ωM : Unit → ℕ → unitInterval) (n : ℕ) :
    let h := execution (fun _ => svtMechanism τ εt) A b ωA ωM n
    let R := Raised τ (eta εt (ωM ())) (xi εt (ωM ())) (stream A b ωA)
    h.length = n ∧
    (h.map fun r => r.2.2.2) = (List.range n).map (fun l => decide (R (l + 1))) ∧
    (∀ l < n, ¬ R l → seq (h.map fun r => inp b r.1 r.2.1) l = stream A b ωA l) ∧
    (¬ R n → h = (List.range n).map (fun t => ((q A ωA t).1, (q A ωA t).2.1, (), false))) := by
  intro h R
  induction n with
  | zero => simp [h, execution]
  | succ n ih =>
    simp only [h] at ih ⊢
    obtain ⟨hlen, hout, hin, hrec⟩ := ih
    set h0 := execution (fun _ => svtMechanism τ εt) A b ωA ωM n with hh0
    set qq := A.query ωA (h0.map fun r => r.2.2.2) with hqq
    set x := inp b qq.1 qq.2.1 with hx
    set I := h0.map (fun r => inp b r.1 r.2.1) with hI
    set o := (svtMechanism τ εt).resp (ωM ()) (I ++ [x]) with ho
    have hexec : execution (fun _ => svtMechanism τ εt) A b ωA ωM (n + 1) =
        h0 ++ [(qq.1, qq.2.1, qq.2.2, o)] := by
      have hfil : (h0.filter fun _ => decide True) = h0 :=
        List.filter_eq_self.2 (fun r _ => by simp)
      simp only [execution, ← hh0, ← hqq]
      rw [hfil]
      rfl
    have hIlen : I.length = n := by simp [hI, hlen]
    have hq : ¬ R n → qq = q A ωA n := by
      intro hr
      have : (h0.map fun r => r.2.2.2) = List.replicate n false := by
        rw [hrec hr, List.map_map]
        simp [Function.comp_def, List.map_const']
      rw [hqq, this]; rfl
    have hin' : ∀ l < n + 1, ¬ R l → seq (I ++ [x]) l = stream A b ωA l := by
      intro l hl hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h' | h'
      · have := hin l h' hr
        simpa [seq, List.getElem?_append_left (hIlen.symm ▸ h')] using this
      · subst h'
        have e : seq (I ++ [x]) l = (x : ℝ) := by
          simp [seq, ← hIlen]
        rw [e, hx, hq hr]
        rfl
    have ho' : o = decide (R (n + 1)) := by
      have h1 := (svtState_spec τ εt (ωM ()) (I ++ [x])).1
      have h2 := raised_congr τ (eta εt (ωM ())) (xi εt (ωM ())) (stream A b ωA)
        (seq (I ++ [x])) (n + 1) hin'
      have hl : (I ++ [x]).length = n + 1 := by simp [hIlen]
      rw [hl, h2] at h1
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact h1
    rw [hexec]
    refine ⟨by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.map_append, hout, List.range_succ, List.map_append]
      simp [ho']
    · intro l hl hr
      have := hin' l hl hr
      simpa [hI, hx, List.map_append] using this
    · intro hr
      have hrn : ¬ R n := fun h => hr (raised_mono _ _ _ _ (Nat.le_succ n) h)
      have hof : o = false := by rw [ho']; exact decide_eq_false hr
      rw [List.range_succ, List.map_append, ← hrec hrn, hof, hq hrn]
      rfl

end Exec

/-! ### Assembly -/

lemma filter_range_unique (p : ℕ → Prop) [DecidablePred p] (T : ℕ)
    (h : ((List.range T).filter fun t => decide (p t)).length ≤ 1) :
    ∃ i, ∀ l < T, l ≠ i → ¬ p l := by
  by_cases hex : ∃ i < T, p i
  · obtain ⟨i, hi, hpi⟩ := hex
    refine ⟨i, fun l hl hne hpl => hne ?_⟩
    have m1 : i ∈ (List.range T).filter fun t => decide (p t) := by
      simp [hi, hpi]
    have m2 : l ∈ (List.range T).filter fun t => decide (p t) := by
      simp [hl, hpl]
    match hL : (List.range T).filter fun t => decide (p t) with
    | [] => rw [hL] at m1; simp at m1
    | [c] =>
      rw [hL] at m1 m2
      simp at m1 m2
      omega
    | c :: d :: rest => rw [hL] at h; simp at h
  · exact ⟨0, fun l hl _ hpl => hex ⟨l, hl, hpl⟩⟩

lemma one_diff {Z : Type} [MeasurableSpace Z] (τ εt : ℝ) (hε : 0 < εt)
    (A : Adversary Unit unitInterval Bool Z)
    (hA : IsSparseComposition (fun _ => svtMechanism τ εt) A 1) (ωA : ℕ → unitInterval) :
    ∃ i, ∀ l < A.T, l ≠ i → stream A false ωA l = stream A true ωA l := by
  classical
  set b0 : ℝ := 2 / εt with hb0
  have hb0pos : 0 < b0 := by positivity
  set K : ℝ := |(A.T : ℝ) - τ| with hK
  have hKnn : 0 ≤ K := abs_nonneg _
  set u : ℝ := 1 - Real.exp (-K / b0) / 2 with hu
  have he1 : Real.exp (-K / b0) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hb0pos.le
  have he0 := Real.exp_pos (-K / b0)
  have hu01 : u ∈ unitInterval := ⟨by linarith, by linarith⟩
  have hhalf : (1/2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  let ω : ℕ → unitInterval := fun k => if k = 0 then ⟨u, hu01⟩ else ⟨1/2, hhalf⟩
  have heta : eta εt ω = K := by
    have hnot : ¬ u < 1 / 2 := by linarith
    have e : 2 * (1 - u) = Real.exp (-K / b0) := by rw [hu]; ring
    simp only [eta, ω, if_true, lapInv, ← hb0, if_neg hnot, e, Real.log_exp]
    field_simp
  have hxi : ∀ l, xi εt ω l = 0 := by
    intro l
    have e : ω (l + 1) = ⟨1/2, hhalf⟩ := if_neg (Nat.succ_ne_zero l)
    unfold xi lapInv
    rw [e]
    norm_num
  have hnr : ¬ Raised τ (eta εt ω) (xi εt ω) (stream A false ωA) A.T := by
    rintro ⟨l, hl, h⟩
    rw [heta, hxi, add_zero] at h
    have h1 : P (stream A false ωA) l ≤ (A.T : ℝ) := by
      have : P (stream A false ωA) l ≤ ∑ _i ∈ Finset.range (l + 1), (1:ℝ) :=
        Finset.sum_le_sum (fun i _ => (inp false _ _).2.2)
      simp at this
      have : ((l:ℝ) + 1) ≤ (A.T : ℝ) := by exact_mod_cast hl
      linarith
    have h2 : (A.T : ℝ) - τ ≤ K := le_abs_self _
    linarith
  have hrec := (exec_spec τ εt A false ωA (fun _ => ω) A.T).2.2.2 hnr
  have hs := (hA.2 false ωA (fun _ => ω)).1
  simp only [hrec, List.filter_map, List.length_map] at hs
  obtain ⟨i, hi⟩ := filter_range_unique (fun t => (q A ωA t).1 ≠ (q A ωA t).2.1) A.T
    (by simpa [Function.comp_def] using hs)
  refine ⟨i, fun l hl hne => ?_⟩
  have := not_not.1 (hi l hl hne)
  simp [stream, inp, this]

lemma slice_le {Z : Type} [MeasurableSpace Z] (τ εt : ℝ) (hε : 0 < εt)
    (A : Adversary Unit unitInterval Bool Z)
    (hA : IsSparseComposition (fun _ => svtMechanism τ εt) A 1) (ωA : ℕ → unitInterval)
    (b b' : Bool) (hbb : b ≠ b') (O : Set Z) (hO : MeasurableSet O) :
    (Measure.infinitePi fun _ : Unit => tapeLaw)
        (Prod.mk ωA ⁻¹' (compositionOutcome (fun _ => svtMechanism τ εt) A b ⁻¹' O)) ≤
      ENNReal.ofReal (Real.exp εt) * (Measure.infinitePi fun _ : Unit => tapeLaw)
        (Prod.mk ωA ⁻¹' (compositionOutcome (fun _ => svtMechanism τ εt) A b' ⁻¹' O)) := by
  classical
  set T := A.T with hT
  let v : ℕ → Z := fun r => A.out ωA ((List.range T).map fun l => decide (r ≤ l))
  let G : Finset ℕ := (Finset.range (T + 1)).filter fun r => v r ∈ O
  let F : Bool → ℕ → Set (Unit → ℕ → unitInterval) := fun c r =>
    (fun ωM => noise εt (T + 1) (ωM ())) ⁻¹' E τ T (stream A c ωA) r
  have hmn : Measurable (fun ωM : Unit → ℕ → unitInterval => noise εt (T + 1) (ωM ())) :=
    (measurable_noise _ _).comp (measurable_pi_apply _)
  have hFm : ∀ c r, MeasurableSet (F c r) := fun c r => hmn (measurableSet_E _ _ _ _)
  have hmeas : ∀ c r, (Measure.infinitePi fun _ : Unit => tapeLaw) (F c r) =
      Measure.pi (fun j : Fin (T + 1) => laplace (scale εt j))
        (E τ T (stream A c ωA) r) := by
    intro c r
    have h1 := measurePreserving_eval_infinitePi (fun _ : Unit => tapeLaw) ()
    have h2 : MeasurePreserving (noise εt (T + 1)) tapeLaw
        (Measure.pi (fun j : Fin (T + 1) => laplace (scale εt j))) :=
      ⟨measurable_noise _ _, map_noise εt hε _⟩
    exact (h2.comp h1).measure_preimage (measurableSet_E _ _ _ _).nullMeasurableSet
  have hslice : ∀ c : Bool,
      Prod.mk ωA ⁻¹' (compositionOutcome (fun _ => svtMechanism τ εt) A c ⁻¹' O)
        = ⋃ r ∈ G, F c r := by
    intro c
    ext ωM
    set R := Raised τ (eta εt (ωM ())) (xi εt (ωM ())) (stream A c ωA) with hR
    have hC : ∀ l < T, (C τ (stream A c ωA) (noise εt (T + 1) (ωM ())) l ↔
        τ + eta εt (ωM ()) < P (stream A c ωA) l + xi εt (ωM ()) l) := by
      intro l hl
      have h0 : 0 < T + 1 := by omega
      have h1 : l + 1 < T + 1 := by omega
      unfold C get
      rw [dif_pos h0, dif_pos h1]
      simp [noise, scale, eta, xi]
    have hmemF : ∀ r ≤ T, (ωM ∈ F c r ↔ (¬ R r ∧ (r < T → R (r + 1)))) := by
      intro r hr
      change (_ ∧ _) ↔ _
      have e1 : (∀ l < r, ¬ C τ (stream A c ωA) (noise εt (T + 1) (ωM ())) l) ↔ ¬ R r := by
        constructor
        · rintro h ⟨l, hl, h'⟩
          exact h l hl ((hC l (by omega)).2 h')
        · intro h l hl h'
          exact h ⟨l, hl, (hC l (by omega)).1 h'⟩
      rw [e1]
      refine and_congr_right (fun hnr => ?_)
      refine imp_congr_right (fun hrT => ?_)
      rw [hC r hrT, hR, raised_succ, ← hR]
      simp [hnr]
    have hout : ∀ r ≤ T, ωM ∈ F c r →
        compositionOutcome (fun _ => svtMechanism τ εt) A c (ωA, ωM) = v r := by
      intro r hr hm
      obtain ⟨h1, h2⟩ := (hmemF r hr).1 hm
      have := (exec_spec τ εt A c ωA ωM T).2.1
      unfold compositionOutcome
      dsimp only
      rw [← hT, this]
      refine congrArg (A.out ωA) (List.map_congr_left (fun l hl => ?_))
      have hlT := List.mem_range.1 hl
      rw [decide_eq_decide, ← hR]
      constructor
      · intro h
        by_contra hc
        exact h1 (raised_mono _ _ _ _ (by omega : l + 1 ≤ r) h)
      · intro h
        exact raised_mono _ _ _ _ (by omega : r + 1 ≤ l + 1) (h2 (by omega))
    have hex : ∃ r ≤ T, ωM ∈ F c r := by
      by_cases h : R T
      · have hex : ∃ n, R n := ⟨T, h⟩
        have hspec := Nat.find_spec hex
        have hle : Nat.find hex ≤ T := Nat.find_le h
        have hpos : Nat.find hex ≠ 0 := by
          intro h0
          rw [h0] at hspec
          obtain ⟨l, hl, _⟩ := hspec
          omega
        refine ⟨Nat.find hex - 1, by omega, (hmemF _ (by omega)).2 ⟨?_, fun _ => ?_⟩⟩
        · exact Nat.find_min hex (by omega)
        · have : Nat.find hex - 1 + 1 = Nat.find hex := by omega
          rw [this]; exact hspec
      · exact ⟨T, le_rfl, (hmemF T le_rfl).2 ⟨h, fun h' => absurd h' (lt_irrefl _)⟩⟩
    simp only [mem_preimage, mem_iUnion, exists_prop]
    constructor
    · intro hO'
      obtain ⟨r, hr, hm⟩ := hex
      refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, hm⟩
      rwa [← hout r hr hm]
    · rintro ⟨r, hr, hm⟩
      obtain ⟨hr1, hr2⟩ := Finset.mem_filter.1 hr
      have := Finset.mem_range.1 hr1
      rw [hout r (by omega) hm]
      exact hr2
  have hdisj : ∀ c, (G : Set ℕ).PairwiseDisjoint (F c) := by
    intro c r hr s hs hne
    have key : ∀ r s : ℕ, r < s → s ≤ T → Disjoint (F c r) (F c s) := by
      intro r s hrs hs
      refine Set.disjoint_left.2 (fun ωM h1 h2 => ?_)
      exact h2.1 r hrs (h1.2 (by omega))
    have b1 : r ≤ T := by
      have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega
    have b2 : s ≤ T := by
      have := Finset.mem_range.1 (Finset.mem_filter.1 hs).1; omega
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact key r s h b2
    · exact (key s r h b1).symm
  obtain ⟨i, hi⟩ := one_diff τ εt hε A hA ωA
  have hdiff : ∀ l < T, l ≠ i → stream A b ωA l = stream A b' ωA l := by
    intro l hl hne
    have := hi l hl hne
    cases b <;> cases b'
    · rfl
    · exact this
    · exact this.symm
    · rfl
  set δ : ℝ := if i < T then stream A b' ωA i - stream A b ωA i else 0 with hδdef
  have hδ : |δ| ≤ 1 := by
    rw [hδdef]
    split_ifs
    · have h1 : 0 ≤ stream A b ωA i := (inp b _ _).2.1
      have h2 : stream A b ωA i ≤ 1 := (inp b _ _).2.2
      have h3 : 0 ≤ stream A b' ωA i := (inp b' _ _).2.1
      have h4 : stream A b' ωA i ≤ 1 := (inp b' _ _).2.2
      rw [abs_le]; constructor <;> linarith
    · simp
  have hP : ∀ l < T, P (stream A b' ωA) l = P (stream A b ωA) l + if i ≤ l then δ else 0 := by
    intro l hl
    have e : P (stream A b' ωA) l - P (stream A b ωA) l = if i ≤ l then δ else 0 := by
      unfold P
      rw [← Finset.sum_sub_distrib]
      have : ∀ k ∈ Finset.range (l + 1), stream A b' ωA k - stream A b ωA k =
          if k = i then δ else 0 := by
        intro k hk
        have hkT : k < T := by
          have := Finset.mem_range.1 hk; omega
        split_ifs with h
        · subst h; rw [hδdef, if_pos hkT]
        · rw [hdiff k hkT h, sub_self]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      simp [Nat.lt_succ_iff]
    linarith
  rw [hslice b, hslice b', measure_biUnion_finset (hdisj b) (fun r _ => hFm b r),
    measure_biUnion_finset (hdisj b') (fun r _ => hFm b' r), Finset.mul_sum]
  refine Finset.sum_le_sum (fun r hr => ?_)
  have hrT : r ≤ T := by
    have := Finset.mem_range.1 (Finset.mem_filter.1 hr).1; omega
  rw [hmeas, hmeas]
  exact E_le τ εt hε T _ _ i δ hδ hP r hrT

lemma law_le {Z : Type} [MeasurableSpace Z] (τ εt : ℝ) (hε : 0 < εt)
    (A : Adversary Unit unitInterval Bool Z)
    (hA : IsSparseComposition (fun _ => svtMechanism τ εt) A 1)
    (b b' : Bool) (hbb : b ≠ b') (O : Set Z) (hO : MeasurableSet O) :
    compositionLaw (fun _ => svtMechanism τ εt) A b O ≤
      ENNReal.ofReal (Real.exp εt) * compositionLaw (fun _ => svtMechanism τ εt) A b' O := by
  unfold compositionLaw
  rw [Measure.map_apply (hA.1 b) hO, Measure.map_apply (hA.1 b') hO,
    Measure.prod_apply (hA.1 b hO), Measure.prod_apply (hA.1 b' hO),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (fun ωA => slice_le τ εt hε A hA ωA b b' hbb O hO)

theorem chk_svt_detector_privacy (τ εt : ℝ) (hεt : 0 < εt) :
    IsContinualDP (svtMechanism τ εt) εt := by
  intro Z _ A hA O hO
  simp only [ENNReal.ofReal_zero, add_zero]
  exact ⟨law_le τ εt hεt A hA false true (by decide) O hO,
    law_le τ εt hεt A hA true false (by decide) O hO⟩

end NodeStableProj.Dev.SVT
end

theorem solution : type_of% @NodeStableProj.Dev.SVT.chk_svt_detector_privacy := @NodeStableProj.Dev.SVT.chk_svt_detector_privacy
