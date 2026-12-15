-- Prove2me | solution 1 for NSChernoff.appendix_step5_lower
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T17:35:46.070133+00:00
-- url     : https://prove2.me/submissions/cb1f822b-76de-4877-a321-bfad3cf90b7a

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical
import Theorems.hex_6f.hex_51.Thm_NSChernoff_eq_7

open MeasureTheory Filter Topology NSChernoff
open scoped ENNReal

section Helpers

private lemma lintegral_pi_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ] :
    ∀ (n : ℕ) (f : Fin n → Ω → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ ω, ∏ j : Fin n, f j (ω j) ∂(prodMeasure μ n) = ∏ j : Fin n, ∫⁻ x, f j x ∂μ
  | 0, _, _ => by
      simp [prodMeasure]
  | n + 1, f, hf => by
      have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
      have hprod_meas : Measurable (fun ω : Fin (n + 1) → Ω => ∏ j : Fin (n + 1), f j (ω j)) :=
        Finset.measurable_prod _ fun j _ => (hf j).comp (measurable_pi_apply j)
      have h1 : ∫⁻ ω, ∏ j : Fin (n + 1), f j (ω j) ∂(prodMeasure μ (n + 1)) =
          ∫⁻ p : Ω × (Fin n → Ω), f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)
            ∂(μ.prod (prodMeasure μ n)) := by
        rw [← hmp.lintegral_comp hprod_meas]
        refine lintegral_congr fun p => ?_
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
      rw [h1]
      have h_pair_meas : Measurable (fun p : Ω × (Fin n → Ω) =>
          f 0 p.1 * ∏ j : Fin n, f j.succ (p.2 j)) :=
        ((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ =>
            (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
      rw [lintegral_prod _ h_pair_meas.aemeasurable]
      have h_inner : ∀ x : Ω,
          ∫⁻ y : Fin n → Ω, f 0 x * ∏ j : Fin n, f j.succ (y j) ∂(prodMeasure μ n) =
            f 0 x * ∏ j : Fin n, ∫⁻ z, f j.succ z ∂μ := by
        intro x
        rw [lintegral_const_mul _
          (Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)),
          lintegral_pi_prod μ n (fun j => f j.succ) (fun j => hf j.succ)]
      simp_rw [h_inner]
      rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

private lemma prodMeasure_withDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (p : Ω → ℝ≥0∞) (hp : Measurable p) (n : ℕ)
    [IsFiniteMeasure (μ.withDensity p)] :
    prodMeasure (μ.withDensity p) n = (prodMeasure μ n).withDensity (fun ω => ∏ j, p (ω j)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have h_ind : ∀ ω : Fin n → Ω,
      (Set.univ.pi s).indicator (fun ω => ∏ j, p (ω j)) ω =
        ∏ j : Fin n, (s j).indicator p (ω j) := by
    intro ω
    by_cases hω : ω ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hω]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Set.indicator_of_mem (hω j (Set.mem_univ j))]
    · rw [Set.indicator_of_notMem hω]
      simp only [Set.mem_univ_pi, not_forall] at hω
      obtain ⟨j, hj⟩ := hω
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj p)
  simp_rw [h_ind]
  rw [lintegral_pi_prod μ n (fun j => (s j).indicator p) (fun j => hp.indicator (hs j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [lintegral_indicator (hs j), withDensity_apply _ (hs j)]

private lemma ereal_coe_mul_le {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  cases x <;> cases y
  · exact le_rfl
  · rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
  · rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
  · exact absurd hxy (by simp)
  · rw [← EReal.coe_mul, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) hc)
  · rw [EReal.coe_mul_top_of_pos hc_pos]; exact le_top
  · exact absurd hxy (by simp)
  · exact absurd hxy (by simp)
  · exact le_rfl

private lemma normLog_mono (n : ℕ) {x y : ℝ≥0∞} (hxy : x ≤ y) :
    normLog n x ≤ normLog n y := by
  unfold normLog
  have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  exact ereal_coe_mul_le hn (ENNReal.log_monotone hxy)

private lemma min_le_rpow_mul_rpow (a b : ℝ≥0∞) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    min a b ≤ b ^ s * a ^ (1 - s) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  calc min a b
      = min a b ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
    _ = min a b ^ (s + (1 - s)) := by ring_nf
    _ = min a b ^ s * min a b ^ (1 - s) := ENNReal.rpow_add_of_nonneg _ _ hs0 h1s
    _ ≤ b ^ s * a ^ (1 - s) := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_left _ _

private lemma affinity_le_one {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1] {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    affinity P0 P1 s ≤ 1 := by
  let μ : Measure Ω := P0 + P1
  have hP0_ac : P0 ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hP1_ac : P1 ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hP0_wd : P0 = μ.withDensity (dens0 P0 P1) := (Measure.withDensity_rnDeriv_eq P0 μ hP0_ac).symm
  have hP1_wd : P1 = μ.withDensity (dens1 P0 P1) := (Measure.withDensity_rnDeriv_eq P1 μ hP1_ac).symm
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hconj : Real.HolderConjugate s⁻¹ (1 - s)⁻¹ := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_inv₀ hs.1 |>.mpr hs.2, ?_⟩
    simp [add_sub_cancel]
  have hf : AEMeasurable (fun ω => dens1 P0 P1 ω ^ s) μ :=
    ((Measure.measurable_rnDeriv P1 μ).pow_const s).aemeasurable
  have hg : AEMeasurable (fun ω => dens0 P0 P1 ω ^ (1 - s)) μ :=
    ((Measure.measurable_rnDeriv P0 μ).pow_const (1 - s)).aemeasurable
  calc affinity P0 P1 s
      ≤ (∫⁻ ω, (dens1 P0 P1 ω ^ s) ^ s⁻¹ ∂μ) ^ (1 / s⁻¹) *
        (∫⁻ ω, (dens0 P0 P1 ω ^ (1 - s)) ^ (1 - s)⁻¹ ∂μ) ^ (1 / (1 - s)⁻¹) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf hg
    _ = (∫⁻ ω, dens1 P0 P1 ω ∂μ) ^ s * (∫⁻ ω, dens0 P0 P1 ω ∂μ) ^ (1 - s) := by
        simp only [one_div, inv_inv, ← ENNReal.rpow_mul, mul_inv_cancel₀ hs.1.ne',
          mul_inv_cancel₀ h1s.ne', ENNReal.rpow_one]
    _ = (P1 Set.univ) ^ s * (P0 Set.univ) ^ (1 - s) := by
        have h1 : ∫⁻ ω, dens1 P0 P1 ω ∂μ = P1 Set.univ := by
          conv_rhs => rw [hP1_wd]
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        have h0 : ∫⁻ ω, dens0 P0 P1 ω ∂μ = P0 Set.univ := by
          conv_rhs => rw [hP0_wd]
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        rw [h1, h0]
    _ = 1 := by simp [measure_univ]

private lemma abs_le_exp_add_exp {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |x| ≤ δ⁻¹ * (Real.exp (δ * x) + Real.exp (-(δ * x))) := by
  have h1 : δ * x ≤ Real.exp (δ * x) := by linarith [Real.add_one_le_exp (δ * x)]
  have h2 : -(δ * x) ≤ Real.exp (-(δ * x)) := by linarith [Real.add_one_le_exp (-(δ * x))]
  have h3 : δ * |x| ≤ Real.exp (δ * x) + Real.exp (-(δ * x)) := by
    rw [abs_eq_max_neg, mul_max_of_nonneg _ _ hδ.le]
    refine max_le ?_ ?_
    · linarith [Real.exp_pos (-(δ * x))]
    · rw [mul_neg]; linarith [Real.exp_pos (δ * x)]
  calc |x| = δ⁻¹ * (δ * |x|) := by field_simp [hδ.ne']
    _ ≤ δ⁻¹ * (Real.exp (δ * x) + Real.exp (-(δ * x))) :=
      mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hδ.le)

private lemma sq_le_exp_add_exp {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    x ^ 2 ≤ (2 / δ ^ 2) * (Real.exp (δ * x) + Real.exp (-(δ * x))) := by
  have hy : 0 ≤ δ * |x| := mul_nonneg hδ.le (abs_nonneg x)
  have hsum := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have hq : (δ * |x|) ^ 2 / 2 ≤ Real.exp (δ * |x|) := by norm_num at hsum; linarith
  have hexp : Real.exp (δ * |x|) ≤ Real.exp (δ * x) + Real.exp (-(δ * x)) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(δ * x))]
    · rw [abs_of_nonpos hx, mul_neg]; linarith [Real.exp_pos (δ * x)]
  have hsq : (δ * |x|) ^ 2 = δ ^ 2 * x ^ 2 := by rw [mul_pow, sq_abs]
  have hbound : δ ^ 2 * x ^ 2 / 2 ≤ Real.exp (δ * x) + Real.exp (-(δ * x)) := by
    linarith [hsq ▸ hq, hexp]
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  calc x ^ 2 = (2 / δ ^ 2) * (δ ^ 2 * x ^ 2 / 2) := by field_simp [hδ2.ne']
    _ ≤ (2 / δ ^ 2) * (Real.exp (δ * x) + Real.exp (-(δ * x))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)

private lemma rpow_mul_rpow_le_endpoints {x y a b t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hat : a ≤ t) (htb : t ≤ b) :
    y ^ t * x ^ (1 - t) ≤ y ^ a * x ^ (1 - a) + y ^ b * x ^ (1 - b) := by
  have h_eq : ∀ r : ℝ, y ^ r * x ^ (1 - r) = x * (y / x) ^ r := by
    intro r
    rw [Real.div_rpow hy.le hx.le, Real.rpow_sub hx, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hx r).ne']
  rw [h_eq t, h_eq a, h_eq b]
  have hyx_pos : 0 < y / x := div_pos hy hx
  rcases le_total (y / x) 1 with hle | hge
  · have h1 : (y / x) ^ t ≤ (y / x) ^ a := Real.rpow_le_rpow_of_exponent_ge hyx_pos hle hat
    have h2 : 0 ≤ x * (y / x) ^ b := by positivity
    nlinarith
  · have h1 : (y / x) ^ t ≤ (y / x) ^ b := Real.rpow_le_rpow_of_exponent_le hge htb
    have h2 : 0 ≤ x * (y / x) ^ a := by positivity
    nlinarith

private lemma integral_sum_sq_prodMeasure {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Y : Ω → ℝ) (hY_int : Integrable Y ν)
    (hY2_int : Integrable (fun x => Y x ^ 2) ν) (hY_zero : ∫ x, Y x ∂ν = 0) :
    ∀ n : ℕ,
      Integrable (fun ω : Fin n → Ω => ∑ j : Fin n, Y (ω j)) (prodMeasure ν n) ∧
      Integrable (fun ω : Fin n → Ω => (∑ j : Fin n, Y (ω j)) ^ 2) (prodMeasure ν n) ∧
      ∫ ω : Fin n → Ω, (∑ j : Fin n, Y (ω j)) ^ 2 ∂(prodMeasure ν n) =
        (n : ℝ) * ∫ x, Y x ^ 2 ∂ν
  | 0 => by
      refine ⟨?_, ?_, ?_⟩ <;> simp
  | n + 1 => by
      obtain ⟨ih1, ih2, ih_eq⟩ := integral_sum_sq_prodMeasure ν Y hY_int hY2_int hY_zero n
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0
      have hmp : MeasurePreserving e.symm (ν.prod (prodMeasure ν n)) (prodMeasure ν (n + 1)) :=
        (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
      have hsum_comp : ∀ p : Ω × (Fin n → Ω),
          (∑ j : Fin (n + 1), Y (e.symm p j)) = Y p.1 + ∑ j : Fin n, Y (p.2 j) := by
        intro p
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
      have h1_fst : Integrable (fun p : Ω × (Fin n → Ω) => Y p.1) (ν.prod (prodMeasure ν n)) := by
        simpa using MeasureTheory.Integrable.mul_prod hY_int (integrable_const (1 : ℝ))
      have h1_snd : Integrable (fun p : Ω × (Fin n → Ω) => ∑ j : Fin n, Y (p.2 j))
          (ν.prod (prodMeasure ν n)) := by
        simpa using MeasureTheory.Integrable.mul_prod (integrable_const (1 : ℝ)) ih1
      have h2_fst : Integrable (fun p : Ω × (Fin n → Ω) => Y p.1 ^ 2)
          (ν.prod (prodMeasure ν n)) := by
        simpa using MeasureTheory.Integrable.mul_prod hY2_int (integrable_const (1 : ℝ))
      have h2_snd : Integrable (fun p : Ω × (Fin n → Ω) => (∑ j : Fin n, Y (p.2 j)) ^ 2)
          (ν.prod (prodMeasure ν n)) := by
        simpa using MeasureTheory.Integrable.mul_prod (integrable_const (1 : ℝ)) ih2
      have h_cross : Integrable
          (fun p : Ω × (Fin n → Ω) => 2 * (Y p.1 * ∑ j : Fin n, Y (p.2 j)))
          (ν.prod (prodMeasure ν n)) :=
        (MeasureTheory.Integrable.mul_prod hY_int ih1).const_mul 2
      have h_int1_prod : Integrable
          ((fun ω : Fin (n + 1) → Ω => ∑ j : Fin (n + 1), Y (ω j)) ∘ e.symm)
          (ν.prod (prodMeasure ν n)) := by
        have : ((fun ω : Fin (n + 1) → Ω => ∑ j : Fin (n + 1), Y (ω j)) ∘ e.symm) =
            fun p => Y p.1 + ∑ j : Fin n, Y (p.2 j) := funext hsum_comp
        rw [this]
        exact h1_fst.add h1_snd
      have h_int2_prod : Integrable
          ((fun ω : Fin (n + 1) → Ω => (∑ j : Fin (n + 1), Y (ω j)) ^ 2) ∘ e.symm)
          (ν.prod (prodMeasure ν n)) := by
        have : ((fun ω : Fin (n + 1) → Ω => (∑ j : Fin (n + 1), Y (ω j)) ^ 2) ∘ e.symm) =
            fun p => Y p.1 ^ 2 + 2 * (Y p.1 * ∑ j : Fin n, Y (p.2 j)) +
              (∑ j : Fin n, Y (p.2 j)) ^ 2 := by
          ext p
          simp only [Function.comp_apply, hsum_comp]
          ring
        rw [this]
        exact (h2_fst.add h_cross).add h2_snd
      refine ⟨(hmp.integrable_comp_emb e.symm.measurableEmbedding).mp h_int1_prod,
        (hmp.integrable_comp_emb e.symm.measurableEmbedding).mp h_int2_prod, ?_⟩
      rw [← hmp.integral_comp e.symm.measurableEmbedding
        (fun ω : Fin (n + 1) → Ω => (∑ j : Fin (n + 1), Y (ω j)) ^ 2)]
      have h_sq_eq : ∀ p : Ω × (Fin n → Ω),
          (∑ j : Fin (n + 1), Y (e.symm p j)) ^ 2 =
            Y p.1 ^ 2 + 2 * (Y p.1 * ∑ j : Fin n, Y (p.2 j)) + (∑ j : Fin n, Y (p.2 j)) ^ 2 := by
        intro p
        rw [hsum_comp p]
        ring
      simp_rw [h_sq_eq]
      rw [integral_add
          (f := fun p : Ω × (Fin n → Ω) => Y p.1 ^ 2 + 2 * (Y p.1 * ∑ j : Fin n, Y (p.2 j)))
          (g := fun p : Ω × (Fin n → Ω) => (∑ j : Fin n, Y (p.2 j)) ^ 2)
          (h2_fst.add h_cross) h2_snd,
        integral_add
          (f := fun p : Ω × (Fin n → Ω) => Y p.1 ^ 2)
          (g := fun p : Ω × (Fin n → Ω) => 2 * (Y p.1 * ∑ j : Fin n, Y (p.2 j)))
          h2_fst h_cross]
      have hI1 : ∫ p : Ω × (Fin n → Ω), Y p.1 ^ 2 ∂(ν.prod (prodMeasure ν n)) =
          ∫ x, Y x ^ 2 ∂ν := by
        have := MeasureTheory.integral_prod_mul (μ := ν) (ν := prodMeasure ν n)
          (fun x => Y x ^ 2) (fun _ => (1 : ℝ))
        simpa [measure_univ] using this
      have hI2 : ∫ p : Ω × (Fin n → Ω),
          2 * (Y p.1 * ∑ j : Fin n, Y (p.2 j)) ∂(ν.prod (prodMeasure ν n)) = 0 := by
        rw [integral_const_mul,
          MeasureTheory.integral_prod_mul (μ := ν) (ν := prodMeasure ν n) Y
            (fun y => ∑ j : Fin n, Y (y j)),
          hY_zero, zero_mul, mul_zero]
      have hI3 : ∫ p : Ω × (Fin n → Ω),
          (∑ j : Fin n, Y (p.2 j)) ^ 2 ∂(ν.prod (prodMeasure ν n)) =
          (n : ℝ) * ∫ x, Y x ^ 2 ∂ν := by
        have := MeasureTheory.integral_prod_mul (μ := ν) (ν := prodMeasure ν n)
          (fun _ => (1 : ℝ)) (fun y => (∑ j : Fin n, Y (y j)) ^ 2)
        simpa [measure_univ, ih_eq] using this
      rw [hI1, hI2, hI3]
      push_cast
      ring

end Helpers

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P0 P1 : Measure Ω)
    [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (φ : ∀ n : ℕ, (Fin n → Ω) → ℝ) (hφ : ∀ n, IsTestFn (φ n)) :
    liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n)))
        atTop ≤
      liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (φ n))) atTop ∧
    chernoffExponent P0 P1 ≤
      liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n)))
        atTop := by
  let μ : Measure Ω := P0 + P1
  let p0 : Ω → ℝ≥0∞ := dens0 P0 P1
  let p1 : Ω → ℝ≥0∞ := dens1 P0 P1
  have hP0_ac : P0 ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hP1_ac : P1 ≪ μ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hP0_wd : P0 = μ.withDensity p0 := (Measure.withDensity_rnDeriv_eq P0 μ hP0_ac).symm
  have hP1_wd : P1 = μ.withDensity p1 := (Measure.withDensity_rnDeriv_eq P1 μ hP1_ac).symm
  have hp0_meas : Measurable p0 := Measure.measurable_rnDeriv _ _
  have hp1_meas : Measurable p1 := Measure.measurable_rnDeriv _ _
  have h_eq7_n : ∀ n : ℕ,
      bayesErr (prodMeasure P0 n) (prodMeasure P1 n) =
        testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) ∧
      testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) =
        2⁻¹ * ∫⁻ ω, min (∏ j, p0 (ω j)) (∏ j, p1 (ω j)) ∂(prodMeasure μ n) := by
    intro n
    have hP0n_wd : prodMeasure P0 n = (prodMeasure μ n).withDensity (fun ω => ∏ j, p0 (ω j)) := by
      have : IsFiniteMeasure (μ.withDensity p0) := hP0_wd ▸ inferInstance
      conv_lhs => rw [hP0_wd]
      exact prodMeasure_withDensity μ p0 hp0_meas n
    have hP1n_wd : prodMeasure P1 n = (prodMeasure μ n).withDensity (fun ω => ∏ j, p1 (ω j)) := by
      have : IsFiniteMeasure (μ.withDensity p1) := hP1_wd ▸ inferInstance
      conv_lhs => rw [hP1_wd]
      exact prodMeasure_withDensity μ p1 hp1_meas n
    have hp0n_meas : Measurable (fun ω : Fin n → Ω => ∏ j, p0 (ω j)) :=
      Finset.measurable_prod _ fun j _ => hp0_meas.comp (measurable_pi_apply j)
    have hp1n_meas : Measurable (fun ω : Fin n → Ω => ∏ j, p1 (ω j)) :=
      Finset.measurable_prod _ fun j _ => hp1_meas.comp (measurable_pi_apply j)
    exact NSChernoff.eq_7 (prodMeasure P0 n) (prodMeasure P1 n) (prodMeasure μ n)
      (fun ω => ∏ j, p0 (ω j)) (fun ω => ∏ j, p1 (ω j))
      hp0n_meas hp1n_meas hP0n_wd hP1n_wd
  -- Part (a): optimality of λ*_n
  have h_part_a :
      liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n)))
          atTop ≤
        liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (φ n)))
          atTop := by
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_) (by isBoundedDefault)
      (by isBoundedDefault)
    apply normLog_mono
    rw [← (h_eq7_n n).1]
    exact iInf₂_le (φ n) (hφ n)
  refine ⟨h_part_a, ?_⟩
  -- Part (b): Chernoff lower bound
  let S : Set Ω := {ω | 0 < p0 ω ∧ p0 ω < ⊤ ∧ 0 < p1 ω ∧ p1 ω < ⊤}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const hp0_meas).inter
      ((measurableSet_lt hp0_meas measurable_const).inter
        ((measurableSet_lt measurable_const hp1_meas).inter
          (measurableSet_lt hp1_meas measurable_const)))
  have hp0_lt_top : ∀ᵐ ω ∂μ, p0 ω < ⊤ := Measure.rnDeriv_lt_top P0 μ
  have hp1_lt_top : ∀ᵐ ω ∂μ, p1 ω < ⊤ := Measure.rnDeriv_lt_top P1 μ
  -- On Sᶜ, the integrand of affinity vanishes a.e. for s ∈ (0, 1)
  have hA_eq_S : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      affinity P0 P1 s = ∫⁻ ω, S.indicator (fun ω => p1 ω ^ s * p0 ω ^ (1 - s)) ω ∂μ := by
    intro s hs
    unfold affinity
    refine lintegral_congr_ae ?_
    filter_upwards [hp0_lt_top, hp1_lt_top] with ω h0top h1top
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      simp only [S, Set.mem_ofPred_eq, not_and_or, not_lt] at hω
      rcases hω with h0 | h0 | h1 | h1
      · have hp0_0 : p0 ω = 0 := nonpos_iff_eq_zero.mp h0
        change p1 ω ^ s * p0 ω ^ (1 - s) = 0
        rw [hp0_0, ENNReal.zero_rpow_of_pos (sub_pos.mpr hs.2), mul_zero]
      · exact absurd h0top (not_lt.mpr h0)
      · have hp1_0 : p1 ω = 0 := nonpos_iff_eq_zero.mp h1
        change p1 ω ^ s * p0 ω ^ (1 - s) = 0
        rw [hp1_0, ENNReal.zero_rpow_of_pos hs.1, zero_mul]
      · exact absurd h1top (not_lt.mpr h1)
  -- Case 1: μ S = 0 (mutually singular)
  by_cases hμS : μ S = 0
  · have hA_half : affinity P0 P1 (1 / 2) = 0 := by
      rw [hA_eq_S (1 / 2) (by norm_num), lintegral_indicator hS_meas,
        setLIntegral_measure_zero S _ hμS]
    have hch : chernoffExponent P0 P1 ≤ ⊥ := by
      calc chernoffExponent P0 P1
          ≤ ENNReal.log (affinity P0 P1 (1 / 2)) :=
            iInf₂_le (1 / 2 : ℝ) (by norm_num)
        _ = ⊥ := by rw [hA_half, ENNReal.log_zero]
    exact hch.trans bot_le
  -- Case 2: μ S > 0
  have hμS_pos : 0 < μ S := pos_iff_ne_zero.mpr hμS
  let c : ℝ≥0∞ := ∫⁻ ω in S, min (p0 ω) (p1 ω) ∂μ
  have hc_pos : 0 < c := by
    by_contra hc0
    have hc_eq : ∫⁻ ω, min (p0 ω) (p1 ω) ∂(μ.restrict S) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hc0)
    have h_ae : (fun ω => min (p0 ω) (p1 ω)) =ᵐ[μ.restrict S] 0 :=
      (lintegral_eq_zero_iff (hp0_meas.min hp1_meas)).mp hc_eq
    have h_zero_ae : ∀ᵐ ω ∂(μ.restrict S), min (p0 ω) (p1 ω) = 0 := h_ae
    have h_pos_ae : ∀ᵐ ω ∂(μ.restrict S), 0 < min (p0 ω) (p1 ω) := by
      rw [ae_restrict_iff' hS_meas]
      exact Eventually.of_forall fun ω hω => lt_min hω.1 hω.2.2.1
    have h_false : ∀ᵐ ω ∂(μ.restrict S), False := by
      filter_upwards [h_zero_ae, h_pos_ae] with ω h1 h2
      exact ne_of_gt h2 h1
    have h_univ : (μ.restrict S) Set.univ = 0 := by
      simpa using h_false
    rw [Measure.restrict_apply_univ] at h_univ
    exact hμS h_univ
  have hc_le_A : ∀ s ∈ Set.Ioo (0 : ℝ) 1, c ≤ affinity P0 P1 s := by
    intro s hs
    rw [hA_eq_S s hs, lintegral_indicator hS_meas]
    exact setLIntegral_mono' hS_meas fun ω _ => min_le_rpow_mul_rpow _ _ hs.1.le hs.2.le
  have hA_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < affinity P0 P1 s :=
    fun s hs => lt_of_lt_of_le hc_pos (hc_le_A s hs)
  have hA_le_one : ∀ s ∈ Set.Ioo (0 : ℝ) 1, affinity P0 P1 s ≤ 1 :=
    fun s hs => affinity_le_one P0 P1 hs
  have hA_ne_top : ∀ s ∈ Set.Ioo (0 : ℝ) 1, affinity P0 P1 s ≠ ⊤ :=
    fun s hs => ne_top_of_le_ne_top ENNReal.one_ne_top (hA_le_one s hs)
  have hA_toReal_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < (affinity P0 P1 s).toReal :=
    fun s hs => ENNReal.toReal_pos (hA_pos s hs).ne' (hA_ne_top s hs)
  -- Define H(s) = log A(s).toReal and L = sInf (H '' (0, 1))
  let H : ℝ → ℝ := fun s => Real.log (affinity P0 P1 s).toReal
  have hlogA_eq_H : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ENNReal.log (affinity P0 P1 s) = (H s : EReal) := by
    intro s hs
    exact ENNReal.log_pos_real (hA_pos s hs).ne' (hA_ne_top s hs)
  have hc_ne_top : c ≠ ⊤ :=
    ne_top_of_le_ne_top (hA_ne_top (1 / 2) (by norm_num)) (hc_le_A (1 / 2) (by norm_num))
  have hc_toReal_pos : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_ne_top
  have hH_bddBelow : BddBelow (H '' Set.Ioo (0 : ℝ) 1) := by
    refine ⟨Real.log c.toReal, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact Real.log_le_log hc_toReal_pos (ENNReal.toReal_mono (hA_ne_top s hs) (hc_le_A s hs))
  have hH_nonempty : (H '' Set.Ioo (0 : ℝ) 1).Nonempty :=
    ⟨H (1 / 2), 1 / 2, by norm_num, rfl⟩
  let L : ℝ := sInf (H '' Set.Ioo (0 : ℝ) 1)
  have hL_le_H : ∀ s ∈ Set.Ioo (0 : ℝ) 1, L ≤ H s :=
    fun s hs => csInf_le hH_bddBelow ⟨s, hs, rfl⟩
  have hch_le_L : chernoffExponent P0 P1 ≤ (L : EReal) := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hLr, hr_lt⟩ := EReal.exists_between_coe_real hlt
    obtain ⟨_, ⟨s, hs, rfl⟩, hHs_lt⟩ := exists_lt_of_csInf_lt hH_nonempty (EReal.coe_lt_coe_iff.mp hLr)
    have hle : chernoffExponent P0 P1 ≤ (H s : EReal) := by
      rw [← hlogA_eq_H s hs]
      exact iInf₂_le s ⟨hs.1.le, hs.2.le⟩
    exact not_lt.mpr hle (lt_trans (EReal.coe_lt_coe_iff.mpr hHs_lt) hr_lt)
  -- It suffices to show (L : EReal) ≤ liminf ...
  refine hch_le_L.trans ?_
  -- Define tilted density w, real density wR, log-likelihood Z, tilted measure Q s
  let w : ℝ → Ω → ℝ≥0∞ := fun s ω => S.indicator (fun ω => p1 ω ^ s * p0 ω ^ (1 - s)) ω
  let wR : ℝ → Ω → ℝ := fun s ω => (w s ω).toReal
  let Z : Ω → ℝ := fun ω => if ω ∈ S then Real.log ((p1 ω).toReal / (p0 ω).toReal) else 0
  have hw_meas : ∀ s : ℝ, Measurable (w s) := fun s =>
    ((hp1_meas.pow_const s).mul (hp0_meas.pow_const (1 - s))).indicator hS_meas
  have hwR_meas : ∀ s : ℝ, Measurable (wR s) := fun s => (hw_meas s).ennreal_toReal
  have hwR_nonneg : ∀ s ω, 0 ≤ wR s ω := fun _ _ => ENNReal.toReal_nonneg
  have hw_ne_top : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ ω, w s ω ≠ ⊤ := by
    intro s hs ω
    by_cases hω : ω ∈ S
    · simp only [w, Set.indicator_of_mem hω]
      exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hs.1.le hω.2.2.2.ne).ne
        (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hs.2.le) hω.2.1.ne).ne
    · simp [w, Set.indicator_of_notMem hω]
  have hwR_eq : ∀ s ω, wR s ω =
      if ω ∈ S then (p1 ω).toReal ^ s * (p0 ω).toReal ^ (1 - s) else 0 := by
    intro s ω
    by_cases hω : ω ∈ S
    · simp only [wR, w, Set.indicator_of_mem hω, if_pos hω, ENNReal.toReal_mul,
        ← ENNReal.toReal_rpow]
    · simp [wR, w, Set.indicator_of_notMem hω, if_neg hω]
  have hZ_meas : Measurable Z := by
    refine Measurable.ite hS_meas ?_ measurable_const
    exact Real.measurable_log.comp (hp1_meas.ennreal_toReal.div hp0_meas.ennreal_toReal)
  have hwR_int : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Integrable (wR s) μ := by
    intro s hs
    refine ⟨(hwR_meas s).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hwR_nonneg s))]
    have h_eq : ∀ ω, ENNReal.ofReal (wR s ω) = w s ω :=
      fun ω => ENNReal.ofReal_toReal (hw_ne_top s hs ω)
    simp_rw [h_eq]
    have h_lint : ∫⁻ ω, w s ω ∂μ = affinity P0 P1 s := (hA_eq_S s hs).symm
    rw [h_lint]
    exact (hA_ne_top s hs).lt_top
  have h_int_wR : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∫ ω, wR s ω ∂μ = (affinity P0 P1 s).toReal := by
    intro s hs
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hwR_nonneg s))
      (hwR_meas s).aestronglyMeasurable]
    have h_eq : ∀ ω, ENNReal.ofReal (wR s ω) = w s ω :=
      fun ω => ENNReal.ofReal_toReal (hw_ne_top s hs ω)
    simp_rw [h_eq]
    have h_lint : ∫⁻ ω, w s ω ∂μ = affinity P0 P1 s := (hA_eq_S s hs).symm
    rw [h_lint]
  have hwR_exp : ∀ s r : ℝ, ∀ ω,
      wR s ω * Real.exp ((r - s) * Z ω) = wR r ω := by
    intro s r ω
    rw [hwR_eq s ω, hwR_eq r ω]
    by_cases hω : ω ∈ S
    · simp only [if_pos hω, Z]
      have h0 : 0 < (p0 ω).toReal := ENNReal.toReal_pos hω.1.ne' hω.2.1.ne
      have h1 : 0 < (p1 ω).toReal := ENNReal.toReal_pos hω.2.2.1.ne' hω.2.2.2.ne
      have hdiv : 0 < (p1 ω).toReal / (p0 ω).toReal := div_pos h1 h0
      rw [mul_comm (r - s), Real.exp_mul, Real.exp_log hdiv, Real.div_rpow h1.le h0.le]
      have h1r : (p1 ω).toReal ^ s * (p1 ω).toReal ^ (r - s) = (p1 ω).toReal ^ r := by
        rw [← Real.rpow_add h1]; ring_nf
      have h0r : (p0 ω).toReal ^ (1 - s) / (p0 ω).toReal ^ (r - s) = (p0 ω).toReal ^ (1 - r) := by
        rw [← Real.rpow_sub h0]; ring_nf
      calc (p1 ω).toReal ^ s * (p0 ω).toReal ^ (1 - s) *
              ((p1 ω).toReal ^ (r - s) / (p0 ω).toReal ^ (r - s))
          = ((p1 ω).toReal ^ s * (p1 ω).toReal ^ (r - s)) *
              ((p0 ω).toReal ^ (1 - s) / (p0 ω).toReal ^ (r - s)) := by ring
        _ = (p1 ω).toReal ^ r * (p0 ω).toReal ^ (1 - r) := by rw [h1r, h0r]
    · simp [if_neg hω]
  -- Moment integrability of wR s * |Z| and wR s * Z^2 under μ
  have hwR_absZ_int : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω => wR s ω * |Z ω|) μ := by
    intro s hs
    let δ : ℝ := min s (1 - s) / 2
    have hδ : 0 < δ := by
      have : 0 < min s (1 - s) := lt_min hs.1 (sub_pos.mpr hs.2)
      dsimp only [δ]
      linarith
    have hsp : s + δ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by linarith [hs.1], ?_⟩
      have : δ ≤ (1 - s) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [hs.2]
    have hsm : s - δ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, by linarith [hs.2]⟩
      have : δ ≤ s / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith [hs.1]
    have hdom : Integrable (fun ω => δ⁻¹ * (wR (s + δ) ω + wR (s - δ) ω)) μ :=
      ((hwR_int (s + δ) hsp).add (hwR_int (s - δ) hsm)).const_mul δ⁻¹
    refine hdom.mono' ((hwR_meas s).mul hZ_meas.abs).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hwR_nonneg s ω) (abs_nonneg _))]
    calc wR s ω * |Z ω|
        ≤ wR s ω * (δ⁻¹ * (Real.exp (δ * Z ω) + Real.exp (-(δ * Z ω)))) :=
          mul_le_mul_of_nonneg_left (abs_le_exp_add_exp hδ (Z ω)) (hwR_nonneg s ω)
      _ = δ⁻¹ * (wR s ω * Real.exp (((s + δ) - s) * Z ω) +
            wR s ω * Real.exp (((s - δ) - s) * Z ω)) := by
          have h1 : (s + δ) - s = δ := by ring
          have h2 : ((s - δ) - s) * Z ω = -(δ * Z ω) := by ring
          rw [h1, h2]; ring
      _ = δ⁻¹ * (wR (s + δ) ω + wR (s - δ) ω) := by
          rw [hwR_exp s (s + δ) ω, hwR_exp s (s - δ) ω]
  have hwR_Z_int : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω => wR s ω * Z ω) μ := by
    intro s hs
    refine (hwR_absZ_int s hs).mono' ((hwR_meas s).mul hZ_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwR_nonneg s ω)]
  have hwR_Z2_int : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Integrable (fun ω => wR s ω * Z ω ^ 2) μ := by
    intro s hs
    let δ : ℝ := min s (1 - s) / 2
    have hδ : 0 < δ := by
      have : 0 < min s (1 - s) := lt_min hs.1 (sub_pos.mpr hs.2)
      dsimp only [δ]
      linarith
    have hsp : s + δ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by linarith [hs.1], ?_⟩
      have : δ ≤ (1 - s) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [hs.2]
    have hsm : s - δ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨?_, by linarith [hs.2]⟩
      have : δ ≤ s / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith [hs.1]
    have hdom : Integrable (fun ω => (2 / δ ^ 2) * (wR (s + δ) ω + wR (s - δ) ω)) μ :=
      ((hwR_int (s + δ) hsp).add (hwR_int (s - δ) hsm)).const_mul (2 / δ ^ 2)
    refine hdom.mono' ((hwR_meas s).mul (hZ_meas.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hwR_nonneg s ω) (sq_nonneg _))]
    calc wR s ω * Z ω ^ 2
        ≤ wR s ω * ((2 / δ ^ 2) * (Real.exp (δ * Z ω) + Real.exp (-(δ * Z ω)))) :=
          mul_le_mul_of_nonneg_left (sq_le_exp_add_exp hδ (Z ω)) (hwR_nonneg s ω)
      _ = (2 / δ ^ 2) * (wR s ω * Real.exp (((s + δ) - s) * Z ω) +
            wR s ω * Real.exp (((s - δ) - s) * Z ω)) := by
          have h1 : (s + δ) - s = δ := by ring
          have h2 : ((s - δ) - s) * Z ω = -(δ * Z ω) := by ring
          rw [h1, h2]; ring
      _ = (2 / δ ^ 2) * (wR (s + δ) ω + wR (s - δ) ω) := by
          rw [hwR_exp s (s + δ) ω, hwR_exp s (s - δ) ω]
  -- Define m(s) = (∫ wR s * Z dμ) / (A s).toReal
  let m : ℝ → ℝ := fun s => (∫ ω, wR s ω * Z ω ∂μ) / (affinity P0 P1 s).toReal
  -- Subgradient inequality: H r ≥ H s + (r - s) * m s
  have h_subgrad : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      H s + (r - s) * m s ≤ H r := by
    intro s hs r hr
    have hAs_pos : 0 < (affinity P0 P1 s).toReal := hA_toReal_pos s hs
    have hAr_pos : 0 < (affinity P0 P1 r).toReal := hA_toReal_pos r hr
    have h_pt : ∀ ω,
        Real.exp ((r - s) * m s) * (wR s ω + (r - s) * (wR s ω * Z ω - m s * wR s ω)) ≤
          wR r ω := by
      intro ω
      have hexp := Real.add_one_le_exp ((r - s) * (Z ω - m s))
      have hmul := mul_le_mul_of_nonneg_left hexp
        (mul_nonneg (hwR_nonneg s ω) (Real.exp_pos ((r - s) * m s)).le)
      calc Real.exp ((r - s) * m s) * (wR s ω + (r - s) * (wR s ω * Z ω - m s * wR s ω))
          = wR s ω * Real.exp ((r - s) * m s) * ((r - s) * (Z ω - m s) + 1) := by ring
        _ ≤ wR s ω * Real.exp ((r - s) * m s) * Real.exp ((r - s) * (Z ω - m s)) := hmul
        _ = wR s ω * Real.exp ((r - s) * Z ω) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ = wR r ω := hwR_exp s r ω
    have h_lhs_int : Integrable
        (fun ω => Real.exp ((r - s) * m s) *
          (wR s ω + (r - s) * (wR s ω * Z ω - m s * wR s ω))) μ :=
      ((hwR_int s hs).add
        (((hwR_Z_int s hs).sub ((hwR_int s hs).const_mul (m s))).const_mul (r - s))).const_mul _
    have h_int_le : ∫ ω, Real.exp ((r - s) * m s) *
          (wR s ω + (r - s) * (wR s ω * Z ω - m s * wR s ω)) ∂μ ≤
        ∫ ω, wR r ω ∂μ :=
      integral_mono h_lhs_int (hwR_int r hr) h_pt
    have h_lhs_eval : ∫ ω, Real.exp ((r - s) * m s) *
          (wR s ω + (r - s) * (wR s ω * Z ω - m s * wR s ω)) ∂μ =
        Real.exp ((r - s) * m s) * (affinity P0 P1 s).toReal := by
      rw [integral_const_mul,
        integral_add (f := fun ω => wR s ω)
          (g := fun ω => (r - s) * (wR s ω * Z ω - m s * wR s ω))
          (hwR_int s hs)
          (((hwR_Z_int s hs).sub ((hwR_int s hs).const_mul (m s))).const_mul (r - s)),
        integral_const_mul,
        integral_sub (f := fun ω => wR s ω * Z ω) (g := fun ω => m s * wR s ω)
          (hwR_Z_int s hs) ((hwR_int s hs).const_mul (m s)),
        integral_const_mul, h_int_wR s hs]
      have hm_cancel : ∫ ω, wR s ω * Z ω ∂μ - m s * (affinity P0 P1 s).toReal = 0 := by
        simp only [m]
        field_simp [hAs_pos.ne']
        ring
      rw [hm_cancel, mul_zero, add_zero]
    rw [h_lhs_eval, h_int_wR r hr] at h_int_le
    have h_exp_le : Real.exp (H s + (r - s) * m s) ≤ (affinity P0 P1 r).toReal := by
      rw [Real.exp_add, Real.exp_log hAs_pos, mul_comm]
      exact h_int_le
    have h_log := Real.log_le_log (Real.exp_pos _) h_exp_le
    rwa [Real.log_exp] at h_log
  -- Continuity of m on compact subintervals [a, b] ⊂ (0, 1)
  have hm_contOn : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 → ContinuousOn m (Set.Icc a b) := by
    intro a b ha hab hb
    have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha, lt_of_le_of_lt hab hb⟩
    have hb_mem : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha hab, hb⟩
    have h_pt_dom : ∀ t ∈ Set.Icc a b, ∀ ω, wR t ω ≤ wR a ω + wR b ω := by
      intro t ht ω
      rw [hwR_eq t ω, hwR_eq a ω, hwR_eq b ω]
      by_cases hω : ω ∈ S
      · simp only [if_pos hω]
        have h0 : 0 < (p0 ω).toReal := ENNReal.toReal_pos hω.1.ne' hω.2.1.ne
        have h1 : 0 < (p1 ω).toReal := ENNReal.toReal_pos hω.2.2.1.ne' hω.2.2.2.ne
        exact rpow_mul_rpow_le_endpoints h0 h1 ht.1 ht.2
      · simp [if_neg hω]
    have h_pt_cont : ∀ ω, ContinuousOn (fun t => wR t ω) (Set.Icc a b) := by
      intro ω
      have : (fun t => wR t ω) =
          if ω ∈ S then fun t => (p1 ω).toReal ^ t * (p0 ω).toReal ^ (1 - t) else fun _ => 0 := by
        ext t
        rw [hwR_eq t ω]
        split_ifs <;> rfl
      rw [this]
      split_ifs with hω
      · have h0 : 0 < (p0 ω).toReal := ENNReal.toReal_pos hω.1.ne' hω.2.1.ne
        have h1 : 0 < (p1 ω).toReal := ENNReal.toReal_pos hω.2.2.1.ne' hω.2.2.2.ne
        exact ((continuous_const.rpow continuous_id (fun _ => Or.inl h1.ne')).mul
          (continuous_const.rpow (continuous_const.sub continuous_id)
            (fun _ => Or.inl h0.ne'))).continuousOn
      · exact continuousOn_const
    have hA_cont : ContinuousOn (fun t => ∫ ω, wR t ω ∂μ) (Set.Icc a b) := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun ω => wR a ω + wR b ω)
        (fun t _ => (hwR_meas t).aestronglyMeasurable)
        (fun t ht => Eventually.of_forall fun ω => ?_)
        ((hwR_int a ha_mem).add (hwR_int b hb_mem))
        (Eventually.of_forall h_pt_cont)
      rw [Real.norm_of_nonneg (hwR_nonneg t ω)]
      exact h_pt_dom t ht ω
    have hnum_cont : ContinuousOn (fun t => ∫ ω, wR t ω * Z ω ∂μ) (Set.Icc a b) := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun ω => wR a ω * |Z ω| + wR b ω * |Z ω|)
        (fun t _ => ((hwR_meas t).mul hZ_meas).aestronglyMeasurable)
        (fun t ht => Eventually.of_forall fun ω => ?_)
        ((hwR_absZ_int a ha_mem).add (hwR_absZ_int b hb_mem))
        (Eventually.of_forall fun ω => (h_pt_cont ω).mul continuousOn_const)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwR_nonneg t ω)]
      calc wR t ω * |Z ω| ≤ (wR a ω + wR b ω) * |Z ω| :=
            mul_le_mul_of_nonneg_right (h_pt_dom t ht ω) (abs_nonneg _)
        _ = wR a ω * |Z ω| + wR b ω * |Z ω| := add_mul _ _ _
    have h_m_eq : Set.EqOn m (fun t => (∫ ω, wR t ω * Z ω ∂μ) / (∫ ω, wR t ω ∂μ)) (Set.Icc a b) := by
      intro t ht
      have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
      simp only [m, h_int_wR t ht_mem]
    refine (hnum_cont.div hA_cont fun t ht => ?_).congr h_m_eq
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 hb⟩
    rw [h_int_wR t ht_mem]
    exact (hA_toReal_pos t ht_mem).ne'
  -- Master Chebyshev lower bound for every s ∈ (0, 1)
  have h_master : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      ((H s + min (-s * m s) ((1 - s) * m s) : ℝ) : EReal) ≤
        liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n)
          (mlTest P0 P1 n))) atTop := by
    intro s hs
    have hAs_pos : 0 < affinity P0 P1 s := hA_pos s hs
    have hAs_ne_top : affinity P0 P1 s ≠ ⊤ := hA_ne_top s hs
    have hAs_toReal_pos : 0 < (affinity P0 P1 s).toReal := hA_toReal_pos s hs
    -- Define tilted probability measure Q = μ.withDensity (fun ω => (A s)⁻¹ * w s ω)
    let q : Ω → ℝ≥0∞ := fun ω => (affinity P0 P1 s)⁻¹ * w s ω
    have hq_meas : Measurable q := measurable_const.mul (hw_meas s)
    let Q : Measure Ω := μ.withDensity q
    have hQ_univ : Q Set.univ = 1 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_const_mul _ (hw_meas s), ← hA_eq_S s hs,
        ENNReal.inv_mul_cancel hAs_pos.ne' hAs_ne_top]
    have : IsProbabilityMeasure Q := ⟨hQ_univ⟩
    have hQ_Sc : Q Sᶜ = 0 := by
      rw [withDensity_apply _ hS_meas.compl]
      have : ∫⁻ ω in Sᶜ, q ω ∂μ = ∫⁻ ω in Sᶜ, 0 ∂μ := by
        refine setLIntegral_congr_fun hS_meas.compl fun ω hω => ?_
        simp [q, w, Set.indicator_of_notMem hω]
      rw [this, lintegral_zero]
    have hQ_S : Q S = 1 := by
      have := measure_add_measure_compl (μ := Q) hS_meas
      rw [hQ_Sc, add_zero, measure_univ] at this
      exact this
    have hq_lt_top : ∀ᵐ ω ∂μ, q ω < ⊤ := Eventually.of_forall fun ω =>
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hAs_pos) (hw_ne_top s hs ω).lt_top
    have hq_toReal : ∀ ω, (q ω).toReal = (affinity P0 P1 s).toReal⁻¹ * wR s ω := by
      intro ω
      simp [q, wR, ENNReal.toReal_mul, ENNReal.toReal_inv]
    -- Integrability & mean of Z and Z^2 under Q
    have hZ_int_Q : Integrable Z Q := by
      rw [integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable hq_lt_top]
      have : (fun ω => (q ω).toReal • Z ω) =
          fun ω => (affinity P0 P1 s).toReal⁻¹ * (wR s ω * Z ω) := by
        ext ω; simp [hq_toReal, mul_assoc]
      rw [this]
      exact (hwR_Z_int s hs).const_mul _
    have hZ2_int_Q : Integrable (fun ω => Z ω ^ 2) Q := by
      rw [integrable_withDensity_iff_integrable_smul₀' hq_meas.aemeasurable hq_lt_top]
      have : (fun ω => (q ω).toReal • Z ω ^ 2) =
          fun ω => (affinity P0 P1 s).toReal⁻¹ * (wR s ω * Z ω ^ 2) := by
        ext ω; simp [hq_toReal, mul_assoc]
      rw [this]
      exact (hwR_Z2_int s hs).const_mul _
    have hZ_mean_Q : ∫ ω, Z ω ∂Q = m s := by
      rw [integral_withDensity_eq_integral_toReal_smul hq_meas hq_lt_top]
      have : (fun ω => (q ω).toReal • Z ω) =
          fun ω => (affinity P0 P1 s).toReal⁻¹ * (wR s ω * Z ω) := by
        ext ω; simp [hq_toReal, mul_assoc]
      rw [this, integral_const_mul]
      simp only [m, div_eq_inv_mul]
    -- Centered variable Y = Z - m s
    let Y : Ω → ℝ := fun ω => Z ω - m s
    have hY_int_Q : Integrable Y Q := hZ_int_Q.sub (integrable_const (m s))
    have hY2_int_Q : Integrable (fun ω => Y ω ^ 2) Q := by
      have : (fun ω => Y ω ^ 2) = fun ω => Z ω ^ 2 - 2 * m s * Z ω + (m s) ^ 2 := by
        ext ω; simp only [Y]; ring
      rw [this]
      exact (hZ2_int_Q.sub (hZ_int_Q.const_mul (2 * m s))).add (integrable_const _)
    have hY_zero_Q : ∫ ω, Y ω ∂Q = 0 := by
      simp only [Y]
      rw [integral_sub hZ_int_Q (integrable_const (m s)), hZ_mean_Q, integral_const]
      simp
    let v : ℝ := ∫ ω, Y ω ^ 2 ∂Q
    have hv_nonneg : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
    -- Prove for every δ > 0 that H s + min(-s*m s, (1-s)*m s) - δ ≤ liminf
    have h_delta : ∀ δ : ℝ, 0 < δ →
        ((H s + min (-s * m s) ((1 - s) * m s) - δ : ℝ) : EReal) ≤
          liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n)
            (mlTest P0 P1 n))) atTop := by
      intro δ hδ
      let α : ℝ := min (-s * m s) ((1 - s) * m s) - δ
      let N : ℕ := max 1 (Nat.ceil (2 * v / δ ^ 2) + 1)
      have h_event : ∀ n : ℕ, N ≤ n →
          ((H s + α + (n : ℝ)⁻¹ * Real.log (1 / 4) : ℝ) : EReal) ≤
            normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n)) := by
        intro n hn
        have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
        have hn_ge : 2 * v / δ ^ 2 < n := by
          have hceil : Nat.ceil (2 * v / δ ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
          have h1 : 2 * v / δ ^ 2 ≤ (Nat.ceil (2 * v / δ ^ 2) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (2 * v / δ ^ 2) : ℝ) + 1 ≤ n := by exact_mod_cast hceil
          linarith
        obtain ⟨_, hSn2_int, hSn2_eq⟩ :=
          integral_sum_sq_prodMeasure Q Y hY_int_Q hY2_int_Q hY_zero_Q n
        let SnY : (Fin n → Ω) → ℝ := fun ω => ∑ j : Fin n, Y (ω j)
        have hSnY_meas : Measurable SnY :=
          Finset.measurable_sum _ fun j _ =>
            (hZ_meas.sub measurable_const).comp (measurable_pi_apply j)
        let En : Set (Fin n → Ω) := {ω | |SnY ω| ≤ (n : ℝ) * δ}
        have hEn_meas : MeasurableSet En :=
          measurableSet_le hSnY_meas.abs measurable_const
        -- Markov bound on Enᶜ
        have hEn_compl_sub : Enᶜ ⊆ {ω | ((n : ℝ) * δ) ^ 2 ≤ SnY ω ^ 2} := by
          intro ω hω
          simp only [En, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
          have h0 : 0 ≤ (n : ℝ) * δ := by positivity
          have : ((n : ℝ) * δ) ^ 2 ≤ |SnY ω| ^ 2 := by nlinarith
          rwa [sq_abs] at this
        have hMarkov := mul_meas_ge_le_integral_of_nonneg
          (Eventually.of_forall fun ω : Fin n → Ω => sq_nonneg (SnY ω))
          hSn2_int (((n : ℝ) * δ) ^ 2)
        rw [Measure.real_def] at hMarkov
        have hQnc_le : (prodMeasure Q n Enᶜ).toReal ≤ 1 / 2 := by
          have h1 : ((n : ℝ) * δ) ^ 2 * (prodMeasure Q n Enᶜ).toReal ≤ (n : ℝ) * v := by
            calc ((n : ℝ) * δ) ^ 2 * (prodMeasure Q n Enᶜ).toReal
                ≤ ((n : ℝ) * δ) ^ 2 *
                    (prodMeasure Q n {ω | ((n : ℝ) * δ) ^ 2 ≤ SnY ω ^ 2}).toReal :=
                  mul_le_mul_of_nonneg_left
                    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hEn_compl_sub))
                    (by positivity)
              _ ≤ ∫ ω, SnY ω ^ 2 ∂(prodMeasure Q n) := hMarkov
              _ = (n : ℝ) * v := hSn2_eq
          have hnd2_pos : 0 < ((n : ℝ) * δ) ^ 2 := by positivity
          have h2 : (prodMeasure Q n Enᶜ).toReal ≤ (n : ℝ) * v / ((n : ℝ) * δ) ^ 2 :=
            (le_div_iff₀' hnd2_pos).mpr h1
          have h3 : (n : ℝ) * v / ((n : ℝ) * δ) ^ 2 ≤ 1 / 2 := by
            have h4 : (n : ℝ) * v / ((n : ℝ) * δ) ^ 2 = v / ((n : ℝ) * δ ^ 2) := by
              field_simp [hn_pos.ne', hδ.ne']
            rw [h4, div_le_div_iff₀ (by positivity) (by norm_num)]
            have h5 : 2 * v < (n : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hn_ge
            linarith
          exact h2.trans h3
        have hQn_ge_half : (2⁻¹ : ℝ≥0∞) ≤ prodMeasure Q n En := by
          have hsum := measure_add_measure_compl (μ := prodMeasure Q n) hEn_meas
          rw [measure_univ] at hsum
          have htoReal : (prodMeasure Q n En).toReal + (prodMeasure Q n Enᶜ).toReal = 1 := by
            rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hsum,
              ENNReal.toReal_one]
          have hge_r : (1 / 2 : ℝ) ≤ (prodMeasure Q n En).toReal := by linarith
          calc (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
                rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
            _ ≤ ENNReal.ofReal (prodMeasure Q n En).toReal := ENNReal.ofReal_le_ofReal hge_r
            _ = prodMeasure Q n En := ENNReal.ofReal_toReal (measure_ne_top _ _)
        -- Intersect En with S^n
        let Sn : Set (Fin n → Ω) := Set.univ.pi (fun _ : Fin n => S)
        have hSn_meas : MeasurableSet Sn := MeasurableSet.univ_pi fun _ => hS_meas
        let Bn : Set (Fin n → Ω) := En ∩ Sn
        have hBn_meas : MeasurableSet Bn := hEn_meas.inter hSn_meas
        have hQn_Sn : prodMeasure Q n Sn = 1 := by
          simp [Sn, prodMeasure, Measure.pi_pi, hQ_S]
        have hQn_Sn_compl : prodMeasure Q n Snᶜ = 0 := by
          have := measure_add_measure_compl (μ := prodMeasure Q n) hSn_meas
          rw [hQn_Sn, measure_univ] at this
          exact ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using this)
        have hQn_Bn : prodMeasure Q n Bn = prodMeasure Q n En := by
          have hdiff : prodMeasure Q n (En \ Bn) = 0 := by
            refine measure_mono_null (fun ω hω => ?_) hQn_Sn_compl
            exact fun hS_mem => hω.2 ⟨hω.1, hS_mem⟩
          have hunion : En = Bn ∪ (En \ Bn) := by
            ext ω; simp [Bn]
          have hdisj : Disjoint Bn (En \ Bn) := disjoint_sdiff_self_right
          conv_rhs => rw [hunion, measure_union hdisj (hEn_meas.diff hBn_meas), hdiff, add_zero]
        -- Pointwise lower bound on Bn
        have h_pt_Bn : ∀ ω ∈ Bn,
            ENNReal.ofReal (Real.exp ((n : ℝ) * α)) * (∏ j : Fin n, w s (ω j)) ≤
              min (∏ j : Fin n, p0 (ω j)) (∏ j : Fin n, p1 (ω j)) := by
          intro ω hω
          have hωEn : |SnY ω| ≤ (n : ℝ) * δ := hω.1
          have hωSn : ∀ j : Fin n, ω j ∈ S := fun j => hω.2 j (Set.mem_univ j)
          have hSnZ : ∑ j : Fin n, Z (ω j) - (n : ℝ) * m s = SnY ω := by
            simp [SnY, Y, Finset.sum_sub_distrib]
          have h1 : ∑ j : Fin n, Z (ω j) ≤ (n : ℝ) * (m s + δ) := by
            linarith [(abs_le.mp hωEn).2, hSnZ]
          have h2 : (n : ℝ) * (m s - δ) ≤ ∑ j : Fin n, Z (ω j) := by
            linarith [(abs_le.mp hωEn).1, hSnZ]
          have h_exp0 : (n : ℝ) * α ≤ -s * ∑ j : Fin n, Z (ω j) := by
            have ha1 : α ≤ -s * m s - δ := by simp [α]
            have hs1 : s ≤ 1 := hs.2.le
            have hsd : -δ ≤ -s * δ := by nlinarith
            nlinarith [hs.1]
          have h_exp1 : (n : ℝ) * α ≤ (1 - s) * ∑ j : Fin n, Z (ω j) := by
            have ha2 : α ≤ (1 - s) * m s - δ := by simp [α]
            have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
            have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
            have hsd : -δ ≤ -(1 - s) * δ := by nlinarith
            nlinarith
          -- Express products via wR and exp
          have hprod_w_ne_top : ∏ j : Fin n, w s (ω j) ≠ ⊤ :=
            ENNReal.prod_ne_top fun j _ => hw_ne_top s hs (ω j)
          have hprod_p0_ne_top : ∏ j : Fin n, p0 (ω j) ≠ ⊤ :=
            ENNReal.prod_ne_top fun j _ => (hωSn j).2.1.ne
          have hprod_p1_ne_top : ∏ j : Fin n, p1 (ω j) ≠ ⊤ :=
            ENNReal.prod_ne_top fun j _ => (hωSn j).2.2.2.ne
          have h_toReal_prod_w : (∏ j : Fin n, w s (ω j)).toReal = ∏ j : Fin n, wR s (ω j) := by
            rw [ENNReal.toReal_prod]
          have h_toReal_prod_p0 : (∏ j : Fin n, p0 (ω j)).toReal =
              Real.exp (-s * ∑ j : Fin n, Z (ω j)) * ∏ j : Fin n, wR s (ω j) := by
            rw [ENNReal.toReal_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            have h0 := hwR_exp s 0 (ω j)
            rw [zero_sub] at h0
            rw [mul_comm, h0, hwR_eq 0 (ω j), if_pos (hωSn j)]
            simp
          have h_toReal_prod_p1 : (∏ j : Fin n, p1 (ω j)).toReal =
              Real.exp ((1 - s) * ∑ j : Fin n, Z (ω j)) * ∏ j : Fin n, wR s (ω j) := by
            rw [ENNReal.toReal_prod, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun j _ => ?_
            have h1e := hwR_exp s 1 (ω j)
            rw [mul_comm, h1e, hwR_eq 1 (ω j), if_pos (hωSn j)]
            simp
          have hprod_wR_nonneg : 0 ≤ ∏ j : Fin n, wR s (ω j) :=
            Finset.prod_nonneg fun j _ => hwR_nonneg s (ω j)
          refine le_min ?_ ?_
          · rw [← ENNReal.ofReal_toReal hprod_w_ne_top, ← ENNReal.ofReal_toReal hprod_p0_ne_top,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            apply ENNReal.ofReal_le_ofReal
            rw [h_toReal_prod_w, h_toReal_prod_p0]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h_exp0) hprod_wR_nonneg
          · rw [← ENNReal.ofReal_toReal hprod_w_ne_top, ← ENNReal.ofReal_toReal hprod_p1_ne_top,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
            apply ENNReal.ofReal_le_ofReal
            rw [h_toReal_prod_w, h_toReal_prod_p1]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h_exp1) hprod_wR_nonneg
        -- Connect prodMeasure Q n Bn to ∫⁻ ω in Bn, ∏ j, w s (ω j) ∂μ^n
        have hQn_wd : prodMeasure Q n =
            (prodMeasure μ n).withDensity (fun ω => ∏ j, q (ω j)) :=
          prodMeasure_withDensity μ q hq_meas n
        have hprod_w_meas : Measurable (fun ω : Fin n → Ω => ∏ j : Fin n, w s (ω j)) :=
          Finset.measurable_prod _ fun j _ => (hw_meas s).comp (measurable_pi_apply j)
        have h_lint_Bn : ∫⁻ ω in Bn, ∏ j : Fin n, w s (ω j) ∂(prodMeasure μ n) =
            affinity P0 P1 s ^ n * prodMeasure Q n Bn := by
          rw [hQn_wd, withDensity_apply _ hBn_meas]
          have h_prod_q : ∀ ω : Fin n → Ω,
              ∏ j : Fin n, q (ω j) = (affinity P0 P1 s ^ n)⁻¹ * ∏ j : Fin n, w s (ω j) := by
            intro ω
            simp only [q, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin, ENNReal.inv_pow]
          simp_rw [h_prod_q]
          rw [lintegral_const_mul _ hprod_w_meas, ← mul_assoc,
            ENNReal.mul_inv_cancel (pow_ne_zero n hAs_pos.ne') (ENNReal.pow_ne_top hAs_ne_top),
            one_mul]
        -- Lower bound on testErr
        have h_err_ge :
            ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp ((n : ℝ) * α) * (affinity P0 P1 s).toReal ^ n) ≤
              testErr (prodMeasure P0 n) (prodMeasure P1 n) (mlTest P0 P1 n) := by
          rw [(h_eq7_n n).2]
          have h1 : ENNReal.ofReal (Real.exp ((n : ℝ) * α)) * (affinity P0 P1 s ^ n * 2⁻¹) ≤
              ∫⁻ ω, min (∏ j, p0 (ω j)) (∏ j, p1 (ω j)) ∂(prodMeasure μ n) := by
            calc ENNReal.ofReal (Real.exp ((n : ℝ) * α)) * (affinity P0 P1 s ^ n * 2⁻¹)
                ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * α)) *
                    (affinity P0 P1 s ^ n * prodMeasure Q n Bn) := by
                  gcongr
                  rw [hQn_Bn]
                  exact hQn_ge_half
              _ = ENNReal.ofReal (Real.exp ((n : ℝ) * α)) *
                    ∫⁻ ω in Bn, ∏ j : Fin n, w s (ω j) ∂(prodMeasure μ n) := by
                  rw [h_lint_Bn]
              _ = ∫⁻ ω in Bn, ENNReal.ofReal (Real.exp ((n : ℝ) * α)) *
                    ∏ j : Fin n, w s (ω j) ∂(prodMeasure μ n) := by
                  rw [lintegral_const_mul _ hprod_w_meas]
              _ ≤ ∫⁻ ω in Bn, min (∏ j, p0 (ω j)) (∏ j, p1 (ω j)) ∂(prodMeasure μ n) :=
                  setLIntegral_mono' hBn_meas h_pt_Bn
              _ ≤ ∫⁻ ω, min (∏ j, p0 (ω j)) (∏ j, p1 (ω j)) ∂(prodMeasure μ n) :=
                  setLIntegral_le_lintegral Bn _
          have h2 : ENNReal.ofReal
                ((1 / 4 : ℝ) * Real.exp ((n : ℝ) * α) * (affinity P0 P1 s).toReal ^ n) =
              2⁻¹ * (ENNReal.ofReal (Real.exp ((n : ℝ) * α)) * (affinity P0 P1 s ^ n * 2⁻¹)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hAs_ne_top]
            have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
              rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
            have hquarter : ENNReal.ofReal (1 / 4 : ℝ) = 2⁻¹ * 2⁻¹ := by
              rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num,
                ENNReal.ofReal_mul (by norm_num), hhalf]
            rw [hquarter]
            ring
          rw [h2]
          gcongr
        -- Apply normLog n to both sides
        have h_pos_arg : 0 < (1 / 4 : ℝ) * Real.exp ((n : ℝ) * α) *
            (affinity P0 P1 s).toReal ^ n := by positivity
        have h_normLog_lhs :
            normLog n (ENNReal.ofReal
                ((1 / 4 : ℝ) * Real.exp ((n : ℝ) * α) * (affinity P0 P1 s).toReal ^ n)) =
              ((H s + α + (n : ℝ)⁻¹ * Real.log (1 / 4) : ℝ) : EReal) := by
          unfold normLog
          rw [ENNReal.log_ofReal_of_pos h_pos_arg, ← EReal.coe_mul]
          congr 1
          rw [Real.log_mul (by positivity) (pow_pos hAs_toReal_pos n).ne',
            Real.log_mul (by norm_num) (Real.exp_pos _).ne',
            Real.log_exp, Real.log_pow]
          simp only [H]
          field_simp [hn_pos.ne']
          ring
        rw [← h_normLog_lhs]
        exact normLog_mono n h_err_ge
      -- Pass to liminf as n → ∞
      have h_tendsto : Tendsto
          (fun n : ℕ => ((H s + α + (n : ℝ)⁻¹ * Real.log (1 / 4) : ℝ) : EReal)) atTop
          (𝓝 ((H s + α : ℝ) : EReal)) := by
        have h_real : Tendsto (fun n : ℕ => H s + α + (n : ℝ)⁻¹ * Real.log (1 / 4)) atTop
            (𝓝 (H s + α)) := by
          have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (1 / 4)) atTop (𝓝 0) := by
            simpa using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.mul_const
              (Real.log (1 / 4))
          simpa using h0.const_add (H s + α)
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp h_real
      calc ((H s + min (-s * m s) ((1 - s) * m s) - δ : ℝ) : EReal)
          = ((H s + α : ℝ) : EReal) := by congr 1; simp [α]; ring
        _ = liminf (fun n : ℕ => ((H s + α + (n : ℝ)⁻¹ * Real.log (1 / 4) : ℝ) : EReal))
              atTop := h_tendsto.liminf_eq.symm
        _ ≤ liminf (fun n : ℕ => normLog n (testErr (prodMeasure P0 n) (prodMeasure P1 n)
              (mlTest P0 P1 n))) atTop :=
            liminf_le_liminf (Filter.eventually_atTop.mpr ⟨N, h_event⟩)
              (by isBoundedDefault) (by isBoundedDefault)
    -- Let δ → 0⁺
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
    have hr_lt' : r < H s + min (-s * m s) ((1 - s) * m s) := EReal.coe_lt_coe_iff.mp hr_lt
    let δ : ℝ := (H s + min (-s * m s) ((1 - s) * m s) - r) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hle := h_delta δ hδ
    have hr_le : (r : EReal) < ((H s + min (-s * m s) ((1 - s) * m s) - δ : ℝ) : EReal) := by
      exact EReal.coe_lt_coe_iff.mpr (by simp only [δ]; linarith)
    exact not_lt.mpr hle (lt_trans hr_gt hr_le)
  -- Now split into 3 regimes for m on (0, 1)
  by_cases h_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < m s
  · -- Regime B: m(s) > 0 for all s ∈ (0, 1)
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
    have hr_lt' : r < L := EReal.coe_lt_coe_iff.mp hr_lt
    let ε : ℝ := (L - r) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨_, ⟨u, hu, rfl⟩, hHu_lt⟩ := exists_lt_of_csInf_lt hH_nonempty (by linarith : L < L + ε)
    let s : ℝ := u / 2
    have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [s]; linarith [hu.1], by dsimp only [s]; linarith [hu.2]⟩
    have hms_pos : 0 < m s := h_pos s hs
    have hmin_eq : min (-s * m s) ((1 - s) * m s) = -s * m s := by
      apply min_eq_left
      nlinarith [hs.1, hs.2]
    have hsub := h_subgrad s hs u hu
    have hu_sub : u - s = s := by simp [s]; ring
    rw [hu_sub] at hsub
    have h_bound : L - ε < H s + min (-s * m s) ((1 - s) * m s) := by
      rw [hmin_eq]
      have hHs_ge : L ≤ H s := hL_le_H s hs
      linarith
    have h_mast := h_master s hs
    have hr_lt2 : (r : EReal) < ((H s + min (-s * m s) ((1 - s) * m s) : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by simp only [ε] at h_bound; linarith)
    exact not_lt.mpr h_mast (lt_trans hr_gt hr_lt2)
  · by_cases h_neg : ∀ s ∈ Set.Ioo (0 : ℝ) 1, m s < 0
    · -- Regime C: m(s) < 0 for all s ∈ (0, 1)
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
      have hr_lt' : r < L := EReal.coe_lt_coe_iff.mp hr_lt
      let ε : ℝ := (L - r) / 2
      have hε : 0 < ε := by dsimp only [ε]; linarith
      obtain ⟨_, ⟨u, hu, rfl⟩, hHu_lt⟩ := exists_lt_of_csInf_lt hH_nonempty (by linarith : L < L + ε)
      let s : ℝ := (1 + u) / 2
      have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp only [s]; linarith [hu.1], by dsimp only [s]; linarith [hu.2]⟩
      have hms_neg : m s < 0 := h_neg s hs
      have hmin_eq : min (-s * m s) ((1 - s) * m s) = (1 - s) * m s := by
        apply min_eq_right
        nlinarith [hs.1, hs.2]
      have hsub := h_subgrad s hs u hu
      have hu_sub : u - s = -(1 - s) := by simp [s]; ring
      rw [hu_sub] at hsub
      have h_bound : L - ε < H s + min (-s * m s) ((1 - s) * m s) := by
        rw [hmin_eq]
        have hHs_ge : L ≤ H s := hL_le_H s hs
        linarith
      have h_mast := h_master s hs
      have hr_lt2 : (r : EReal) < ((H s + min (-s * m s) ((1 - s) * m s) : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by simp only [ε] at h_bound; linarith)
      exact not_lt.mpr h_mast (lt_trans hr_gt hr_lt2)
    · -- Regime A: ∃ s1 with m s1 ≤ 0 and ∃ s2 with 0 ≤ m s2 → IVT gives s* with m s* = 0
      push Not at h_pos h_neg
      obtain ⟨s1, hs1, hms1⟩ := h_pos
      obtain ⟨s2, hs2, hms2⟩ := h_neg
      have h_exists_zero : ∃ s ∈ Set.Ioo (0 : ℝ) 1, m s = 0 := by
        rcases le_total s1 s2 with hle | hle
        · have hcont : ContinuousOn m (Set.Icc s1 s2) := hm_contOn hs1.1 hle hs2.2
          have hmem : (0 : ℝ) ∈ Set.Icc (m s1) (m s2) := ⟨hms1, hms2⟩
          obtain ⟨s, hs_mem, hms⟩ := intermediate_value_Icc hle hcont hmem
          exact ⟨s, ⟨lt_of_lt_of_le hs1.1 hs_mem.1, lt_of_le_of_lt hs_mem.2 hs2.2⟩, hms⟩
        · have hcont : ContinuousOn m (Set.Icc s2 s1) := hm_contOn hs2.1 hle hs1.2
          have hmem : (0 : ℝ) ∈ Set.Icc (m s1) (m s2) := ⟨hms1, hms2⟩
          obtain ⟨s, hs_mem, hms⟩ := intermediate_value_Icc' hle hcont hmem
          exact ⟨s, ⟨lt_of_lt_of_le hs2.1 hs_mem.1, lt_of_le_of_lt hs_mem.2 hs1.2⟩, hms⟩
      obtain ⟨s, hs, hms⟩ := h_exists_zero
      have h_mast := h_master s hs
      simp only [hms, mul_zero, min_self, add_zero] at h_mast
      exact (EReal.coe_le_coe_iff.mpr (hL_le_H s hs)).trans h_mast
