-- Prove2me | solution 1 for BOLDSelect.Balance.bold_root_increment_lil_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:12.230521+00:00
-- url     : https://prove2.me/submissions/d52b972f-0980-4d5f-ac1b-4615addf8c8b

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian
import Theorems.hex_75.hex_76.Thm_BOLDSelect_Balance_bold_consistency_of_regular
import Theorems.hex_8b.hex_02.Thm_BOLDSelect_Balance_bold_sample_sizes_same_order_of_regular
import Theorems.hex_ce.hex_6a.Thm_BOLDSelect_Balance_sampleCount_sum
import Theorems.hex_75.hex_8c.Thm_BOLDSelect_Balance_root_increment_lil_gaussian

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma g4_spos {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (x : Fin M) : 0 < (s x : ℝ) :=
  lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))

lemma g4_rateD {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (u θ : ℝ) :
    rateD Fam x u θ = (u - θ) / (s x : ℝ) := by
  unfold rateD
  have hf : (fun v => (rateI Fam x v θ).toReal) = fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)) := by
    funext v; rw [rateI_gaussian Fam s hs hFam, EReal.toReal_coe]
  rw [hf]
  have hd : HasDerivAt (fun v => (v - θ) ^ 2 / (2 * (s x : ℝ)))
      ((2 : ℕ) * (u - θ) ^ (2 - 1) * 1 / (2 * (s x : ℝ))) u :=
    (((hasDerivAt_id u).sub_const θ).pow 2).div_const _
  rw [hd.deriv]
  have hv := g4_spos s hs x
  field_simp
  push_cast
  ring

lemma g4_effDom {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (x : Fin M) (p : ℝ × ℝ) :
    p ∈ effDom Fam x := by
  unfold effDom
  have : {p : ℝ × ℝ | rateI Fam x p.1 p.2 ≠ ⊤} = Set.univ := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [rateI_gaussian Fam s hs hFam]
    exact EReal.coe_ne_top _
  rw [this, interior_univ]
  trivial


lemma g4_conditions {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ) :
    ParameterSpace Fam μ (fun _ => Set.univ) (fun x => μ x - 1) (fun x => μ x + 1) ∧
    Assumption1 Fam (fun x => μ x - 1) (fun x => μ x + 1) ∧
    Assumption2 Fam (fun x => μ x - 1) (fun x => μ x + 1) ∧ Assumption3 Fam ∧
    (∀ x, ∀ q ∈ (fun _ => (Set.univ : Set ℝ)) x, ∃ ρ > 0, ∃ κ > 0, ∃ L : ℝ, ∀ θ v : ℝ,
      |θ - q| < ρ → |v - q| < ρ →
      κ * |v - θ| ≤ |rateD Fam x v θ| ∧ |rateD Fam x v θ| ≤ L * |v - θ|) := by
  have hI := rateI_gaussian Fam s hs hFam
  have hD := g4_rateD Fam s hs hFam
  have hE := g4_effDom Fam s hs hFam
  have hsp := g4_spos s hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ParameterSpace
    refine ⟨fun x => ⟨isOpen_univ, Set.ordConnected_univ, Set.subset_univ _, by simp⟩,
      fun x θ _ => ⟨?_, ?_⟩, fun x y θ _ θ' _ u _ => hE x _⟩
    · rw [hFam]
      exact (memLp_one_iff_integrable).1 (memLp_id_gaussianReal (μ := θ) (v := s x) 1)
    · rw [hFam]; exact integral_id_gaussianReal
  · -- Assumption 1
    intro x ε hε
    have hv := hsp x
    refine ⟨min (ε ^ 2 / (2 * (s x : ℝ))) (ε / s x), lt_min (by positivity) (by positivity),
      fun θ _ u hu => ⟨?_, fun _ => ?_⟩⟩
    · rw [hI]
      refine EReal.coe_le_coe_iff.mpr ((min_le_left _ _).trans ?_)
      have h1 : ε ^ 2 ≤ (u - θ) ^ 2 := by
        have := sq_abs (u - θ)
        nlinarith [abs_nonneg (u - θ)]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    · rw [hD, abs_div, abs_of_pos hv]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right hu.le hv.le)
  · -- Assumption 2
    intro x
    have hv := hsp x
    refine ⟨fun θ _ u _ => ⟨?_, ?_⟩, fun ε hε => ?_⟩
    · have hf : (fun p : ℝ × ℝ => rateI Fam x p.1 p.2)
          = fun p : ℝ × ℝ => (((p.1 - p.2) ^ 2 / (2 * (s x : ℝ)) : ℝ) : EReal) := by
        funext p; exact hI x p.1 p.2
      rw [hf]
      exact (continuous_coe_real_ereal.comp (by fun_prop)).continuousAt
    · have hf : (fun p : ℝ × ℝ => rateD Fam x p.1 p.2)
          = fun p : ℝ × ℝ => (p.1 - p.2) / (s x : ℝ) := by
        funext p; exact hD x p.1 p.2
      rw [hf]
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - p.2) / (s x : ℝ)).continuousAt
    · refine ⟨min 1 (ε * s x), lt_min one_pos (by positivity), fun θ _ u hu => ⟨?_, ?_⟩⟩
      · rw [hI]
        refine EReal.coe_lt_coe_iff.mpr ?_
        rw [div_lt_iff₀ (by positivity)]
        have h1 : |u - θ| < 1 := hu.trans_le (min_le_left _ _)
        have h2 : |u - θ| < ε * s x := hu.trans_le (min_le_right _ _)
        have h3 : (u - θ) ^ 2 ≤ |u - θ| := by
          rw [← sq_abs]; nlinarith [abs_nonneg (u - θ)]
        nlinarith
      · rw [hD, abs_div, abs_of_pos hv, div_lt_iff₀ hv]
        exact hu.trans_le (min_le_right _ _)
  · -- Assumption 3
    intro x y
    refine ⟨(s y : ℝ) / s x, div_pos (hsp y) (hsp x), fun u θ _ _ _ => le_of_eq ?_⟩
    rw [hD, hD, abs_div, abs_div, abs_of_pos (hsp x), abs_of_pos (hsp y), abs_sub_comm θ u]
    have := hsp x; have := hsp y
    field_simp
  · -- local non-degeneracy
    intro x q _
    refine ⟨1, one_pos, 1 / s x, by have := hsp x; positivity, 1 / s x, fun θ v _ _ => ?_⟩
    rw [hD, abs_div, abs_of_pos (hsp x)]
    constructor <;> apply le_of_eq <;> ring



end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) → ∀ x y,
      |root Fam (sampleCount (fun m => X m ω) (n + m))
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) (n + m)) x y -
        root Fam (sampleCount (fun m => X m ω) n)
          (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n) x y|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by
  have hFamP : ∀ x θ, IsProbabilityMeasure (Fam x θ) := by
    intro x θ; rw [hFam]; infer_instance
  obtain ⟨h1, h2, h3, h4, h5⟩ := g4_conditions Fam s hs hFam μ
  have hH : ∀ x, μ x - 1 < μ x + 1 ∧ μ x ∈ Set.Ioo (μ x - 1) (μ x + 1) :=
    fun x => ⟨by linarith, by constructor <;> linarith⟩
  have hcons := bold_consistency_of_regular hM P Fam hFamP μ hμ _ _ hH _ h1 h2 h3 h4 h5 W hW θ0
    (fun _ => Set.mem_univ _) X hX
  have hord := bold_sample_sizes_same_order_of_regular hM P Fam hFamP μ hμ _ _ hH _ h1 h2 h3 h4 h5
    W hW θ0 (fun _ => Set.mem_univ _) X hX
  -- the increment bounds for countably many constants
  have hR : ∀ (k K : ℕ) (x y : Fin M), ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ xs : ℕ → Fin M,
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) →
      1 / ((k : ℝ) + 1) * n ≤ sampleCount xs n x → 1 / ((k : ℝ) + 1) * n ≤ sampleCount xs n y →
      |root Fam (sampleCount xs (n + m)) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y -
        root Fam (sampleCount xs n) (sampleMean θ0 (fun z k => W z k ω) xs n) x y|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := fun k K x y =>
    root_increment_lil_gaussian Fam s hs hFam P μ W hW θ0 x y (1 / ((k : ℝ) + 1)) K
      (by positivity) (Nat.cast_nonneg K)
  choose C hC using hR
  have hall : ∀ᵐ ω ∂P, ∀ (k K : ℕ) (x y : Fin M), ∀ xs : ℕ → Fin M,
      ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (m : ℝ) ≤ K * Real.sqrt (n * Real.log (Real.log n)) →
      1 / ((k : ℝ) + 1) * n ≤ sampleCount xs n x → 1 / ((k : ℝ) + 1) * n ≤ sampleCount xs n y →
      |root Fam (sampleCount xs (n + m)) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y -
        root Fam (sampleCount xs n) (sampleMean θ0 (fun z k => W z k ω) xs n) x y|
        ≤ C k K x y * Real.sqrt (Real.log (Real.log n) / n) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro K
    rw [ae_all_iff]; intro x; rw [ae_all_iff]; intro y
    exact hC k K x y
  filter_upwards [hall, hcons, hord] with ω hA hc ho
  intro K hK
  set xs : ℕ → Fin M := fun m => X m ω with hxs
  set N : ℕ → Fin M → ℕ := fun n => sampleCount xs n with hN
  have hKb : ∀ x y, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, (N n x : ℝ) ≤ K * N n y := by
    intro x y
    obtain ⟨B, hB1, hB2⟩ := exists_between (ho x y)
    refine ⟨B.toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hB1, (hc y).eventually_gt_atTop 0] with n hn hp
    have h0 : (N n y : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
    have h1 := (ENNReal.div_le_iff h0 (ENNReal.natCast_ne_top _)).1 hn.le
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hB2.ne (ENNReal.natCast_ne_top _)) h1
    simpa [ENNReal.toReal_mul] using h2
  choose B hB0 hBe using hKb
  set T : ℝ := 1 + ∑ x, ∑ y, B y x with hT
  have hT1 : 1 ≤ T := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_nonneg (fun y (_ : y ∈ Finset.univ) => hB0 y x))
    linarith
  have hlin : ∀ᶠ n in atTop, ∀ x, (1 / T) * n ≤ N n x := by
    rw [eventually_all]; intro x
    have hall' : ∀ᶠ n in atTop, ∀ y, (N n y : ℝ) ≤ B y x * N n x := by
      rw [eventually_all]; intro y; exact hBe y x
    filter_upwards [hall'] with n hn
    have hsum : (n : ℝ) = ∑ y, (N n y : ℝ) := by
      have := sampleCount_sum xs n; exact_mod_cast this.symm
    have hle : (n : ℝ) ≤ (∑ y, B y x) * N n x := by
      rw [hsum, Finset.sum_mul]; exact Finset.sum_le_sum (fun y _ => hn y)
    have hKx : ∑ y, B y x ≤ T := by
      have hs1 : ∑ y, B y x ≤ ∑ x', ∑ y, B y x' :=
        Finset.single_le_sum (f := fun x' => ∑ y, B y x')
          (fun x' _ => Finset.sum_nonneg (fun y _ => hB0 y x')) (Finset.mem_univ x)
      linarith
    have hNx : (0 : ℝ) ≤ N n x := Nat.cast_nonneg _
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  set k : ℕ := ⌈T⌉₊ with hk
  set K' : ℕ := ⌈K⌉₊ with hK'
  have hkT : 1 / ((k : ℝ) + 1) ≤ 1 / T := by
    apply one_div_le_one_div_of_le (by linarith)
    have := Nat.le_ceil T; linarith
  refine ⟨∑ x, ∑ y, |C k K' x y|, ?_⟩
  have hev : ∀ᶠ n : ℕ in atTop, ∀ x y, ∀ m : ℕ,
      (m : ℝ) ≤ K' * Real.sqrt (n * Real.log (Real.log n)) →
      1 / ((k : ℝ) + 1) * n ≤ sampleCount xs n x → 1 / ((k : ℝ) + 1) * n ≤ sampleCount xs n y →
      |root Fam (sampleCount xs (n + m)) (sampleMean θ0 (fun z k => W z k ω) xs (n + m)) x y -
        root Fam (sampleCount xs n) (sampleMean θ0 (fun z k => W z k ω) xs n) x y|
        ≤ C k K' x y * Real.sqrt (Real.log (Real.log n) / n) := by
    rw [eventually_all]; intro x; rw [eventually_all]; intro y
    exact hA k K' x y xs
  filter_upwards [hev, hlin] with n hn hl m hm x y
  have hm' : (m : ℝ) ≤ K' * Real.sqrt (n * Real.log (Real.log n)) :=
    hm.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Real.sqrt_nonneg _))
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx : 1 / ((k : ℝ) + 1) * n ≤ sampleCount xs n x :=
    (mul_le_mul_of_nonneg_right hkT hnn).trans (hl x)
  have hy : 1 / ((k : ℝ) + 1) * n ≤ sampleCount xs n y :=
    (mul_le_mul_of_nonneg_right hkT hnn).trans (hl y)
  refine (hn x y m hm' hx hy).trans ?_
  have hR0 : 0 ≤ Real.sqrt (Real.log (Real.log n) / n) := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hR0
  calc C k K' x y ≤ |C k K' x y| := le_abs_self _
    _ ≤ ∑ y', |C k K' x y'| := Finset.single_le_sum (f := fun y' => |C k K' x y'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    _ ≤ ∑ x', ∑ y', |C k K' x' y'| := Finset.single_le_sum (f := fun x' => ∑ y', |C k K' x' y'|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ x)


