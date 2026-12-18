-- Prove2me | solution 1 for StochOptCoupling.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:01:36.14939+00:00
-- url     : https://prove2.me/submissions/cb7e57b1-c75b-4aa6-8a1f-8a644998076c

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt


open MeasureTheory Filter Topology TopologicalSpace
open scoped Pointwise

namespace StochOptCoupling

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma IsTestCone.measurable_of_mem [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) : Measurable g := by
  obtain ⟨u, hu, -, hlim⟩ := hC.approx_above g hg
  exact measurable_of_tendsto_metrizable (fun n => (hu n).2.measurable) (tendsto_pi_nhds.2 hlim)

lemma IsTestCone.integrable_of_mem [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable g μ := by
  obtain ⟨B, hB⟩ := (hC.bddUSC g hg).2
  exact Integrable.of_bound (hC.measurable_of_mem hg).aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

lemma integrable_of_continuous [CompactSpace X] [OpensMeasurableSpace X] {f : X → ℝ}
    (hf : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- The integral of a member of a test cone is the limit of the integrals of its continuous
approximations from above. -/
lemma IsTestCone.tendsto_integral_approx [CompactSpace X] [PseudoMetrizableSpace X]
    [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {g : X → ℝ} (hg : g ∈ C) {u : ℕ → X → ℝ}
    (hu : ∀ n, u n ∈ C ∧ Continuous (u n)) (hanti : Antitone u)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x))) (μ : Measure X) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨B, hB⟩ := (hC.bddUSC g hg).2
  obtain ⟨B0, hB0⟩ := (isCompact_univ.image (hu 0).2.abs).isBounded.bddAbove
  refine tendsto_integral_of_dominated_convergence (fun _ => B0 + B)
    (fun n => (hu n).2.aestronglyMeasurable) (integrable_const _) (fun n => ?_)
    (Eventually.of_forall hlim)
  refine Eventually.of_forall fun x => ?_
  have h1 : g x ≤ u n x := Antitone.le_of_tendsto (fun a b hab => hanti hab x) (hlim x) n
  have h2 : u n x ≤ u 0 x := hanti (Nat.zero_le n) x
  have h3 : |u 0 x| ≤ B0 := hB0 ⟨x, Set.mem_univ _, rfl⟩
  have h4 := hB x
  rw [abs_le] at h3 h4
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- To check `ν ⪯_C μ` it suffices to test continuous members of `C`. -/
lemma stochLE_of_continuous [CompactSpace X] [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    {C : Set (X → ℝ)} (hC : IsTestCone C) {ν μ : Measure X} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (h : ∀ g ∈ C, Continuous g → ∫ x, g x ∂ν ≤ ∫ x, g x ∂μ) :
    StochLE C ν μ := by
  intro g hg
  obtain ⟨u, hu, hanti, hlim⟩ := hC.approx_above g hg
  exact le_of_tendsto_of_tendsto' (hC.tendsto_integral_approx hg hu hanti hlim ν)
    (hC.tendsto_integral_approx hg hu hanti hlim μ) fun n => h _ (hu n).1 (hu n).2

end

/-- Generic: an infimum of a family of feasible values is sublinear. -/
lemma sInf_sublinear {E : Type*} [AddCommGroup E] [Module ℝ E] (S : E → Set ℝ)
    (hne : ∀ F, (S F).Nonempty) (hbdd : ∀ F, BddBelow (S F))
    (hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G))
    (hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F))
    (hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F) :
    (∀ c : ℝ, 0 < c → ∀ F, sInf (S (c • F)) = c * sInf (S F)) ∧
    (∀ F G, sInf (S (F + G)) ≤ sInf (S F) + sInf (S G)) := by
  constructor
  · intro c hc F
    have : S (c • F) = c • S F := by
      ext a
      rw [Set.mem_smul_set]
      constructor
      · intro ha
        exact ⟨a / c, hsmul' c hc F a ha, by simp [smul_eq_mul]; field_simp⟩
      · rintro ⟨b, hb, rfl⟩
        exact hsmul c hc F b hb
    rw [this, Real.sInf_smul_of_nonneg hc.le, smul_eq_mul]
  · intro F G
    have h1 : ∀ b ∈ S G, sInf (S (F + G)) - b ≤ sInf (S F) := by
      intro b hb
      refine le_csInf (hne F) fun a ha => ?_
      have := csInf_le (hbdd (F + G)) (hadd F G a b ha hb)
      linarith
    have h2 : sInf (S (F + G)) - sInf (S F) ≤ sInf (S G) := by
      refine le_csInf (hne G) fun b hb => ?_
      have := h1 b hb
      linarith
    linarith

/-- Generic: the functional `c • D ↦ c * N D` on the span of `D` is dominated by a sublinear `N`
with `N 0 ≥ 0`. -/
lemma mkSpan_le {E : Type*} [AddCommGroup E] [Module ℝ E] (N : E → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ F, N (c • F) = c * N F)
    (N_add : ∀ F G, N (F + G) ≤ N F + N G) (N_zero : 0 ≤ N 0) (D : E) (c : ℝ) :
    c * N D ≤ N (c • D) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have h1 : N 0 ≤ N D + N (-D) := by simpa using N_add D (-D)
    have h2 : c • D = (-c) • (-D) := by simp
    rw [h2, N_hom (-c) (by linarith)]
    nlinarith
  · simpa using N_zero
  · rw [N_hom c hc]

end StochOptCoupling


open MeasureTheory

namespace StochOptCoupling

theorem exists_prob_of_sublinear {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (N : C(Y, ℝ) → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ F, N (c • F) = c * N F)
    (N_add : ∀ F G, N (F + G) ≤ N F + N G)
    (N_nonpos : ∀ F : C(Y, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0)
    (N_one : N 1 ≤ 1) (N_neg_one : N (-1) ≤ -1)
    (ℓ : C(Y, ℝ) →ₗ.[ℝ] ℝ) (hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F) :
    ∃ π : Measure Y, IsProbabilityMeasure π ∧ (∀ F : C(Y, ℝ), ∫ y, F y ∂π ≤ N F) ∧
      ∀ F : ℓ.domain, ∫ y, (F : C(Y, ℝ)) y ∂π = ℓ F := by
  obtain ⟨g, hgext, hgN⟩ := exists_extension_of_le_sublinear ℓ N N_hom N_add hℓ
  have hmono : ∀ F G : C(Y, ℝ), F ≤ G → g F ≤ g G := by
    intro F G hFG
    have : g (F - G) ≤ 0 :=
      (hgN _).trans (N_nonpos _ (fun y => by simpa using sub_nonpos.2 (hFG y)))
    simpa [map_sub, sub_nonpos] using this
  let Λ : CompactlySupportedContinuousMap Y ℝ →ₚ[ℝ] ℝ :=
  { toFun f := g f.toContinuousMap
    map_add' f f' := by
      rw [← map_add]; rfl
    map_smul' c f := by
      rw [← map_smul]; rfl
    monotone' f f' hff' := hmono _ _ hff' }
  let π := RealRMK.rieszMeasure Λ
  have hint : ∀ F : C(Y, ℝ), ∫ y, F y ∂π = g F := by
    intro F
    exact RealRMK.integral_rieszMeasure Λ ⟨F, HasCompactSupport.of_compactSpace _⟩
  have hg1 : g 1 = 1 := by
    have h1 : g 1 ≤ 1 := (hgN 1).trans N_one
    have h2 : g (-1) ≤ -1 := (hgN _).trans N_neg_one
    rw [map_neg] at h2
    linarith
  have hprob : IsProbabilityMeasure π := by
    constructor
    have := hint 1
    simp only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, hg1] at this
    rw [Measure.real] at this
    have hfin : π Set.univ ≠ ⊤ := measure_ne_top π _
    rw [← ENNReal.ofReal_toReal hfin, this, ENNReal.ofReal_one]
  refine ⟨π, hprob, fun F => (hint F).trans_le (hgN F), fun F => (hint F).trans (hgext F)⟩

end StochOptCoupling


open MeasureTheory Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace StochOptCoupling

/-- If `∫ f φ dμ ≤ 0` for every nonnegative bounded continuous `f`, then `φ ≤ 0` a.e. -/
lemma ae_nonpos_of_forall_integral_mul_nonpos {X : Type*} [TopologicalSpace X]
    [PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {φ : X → ℝ} (hφm : Measurable φ) (hφ : Integrable φ μ)
    (h : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∫ x, f x * φ x ∂μ ≤ 0) : ∀ᵐ x ∂μ, φ x ≤ 0 := by
  -- Step 1: closed sets
  have hclosed : ∀ K : Set X, IsClosed K → ∫ x in K, φ x ∂μ ≤ 0 := by
    intro K hK
    let f : ℕ → X →ᵇ ℝ := fun n => ⟨⟨fun x => (hK.apprSeq n x : ℝ),
      Continuous.comp' NNReal.continuous_coe (hK.apprSeq n).continuous⟩,
      (hK.apprSeq n).map_bounded'⟩
    have hf : ∀ n x, f n x = (hK.apprSeq n x : ℝ) := fun n x => rfl
    have hlim : Tendsto (fun n => ∫ x, f n x * φ x ∂μ) atTop
        (𝓝 (∫ x, K.indicator (fun _ => (1 : ℝ)) x * φ x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |φ x|)
        (fun n => ((f n).continuous.measurable.mul hφm).aestronglyMeasurable) hφ.abs
        (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [hf, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have : ((hK.apprSeq n x : ℝ≥0) : ℝ) ≤ 1 := by
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hK n x
        nlinarith [abs_nonneg (φ x)]
      · have h1 := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hK) x
        have h2 := (NNReal.continuous_coe.tendsto _).comp h1
        have e : ((K.indicator (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ) =
            K.indicator (fun _ => (1 : ℝ)) x := by
          by_cases hx : x ∈ K <;> simp [hx]
        rw [← e]
        exact Tendsto.mul_const _ h2
    have hle : ∫ x, K.indicator (fun _ => (1 : ℝ)) x * φ x ∂μ ≤ 0 :=
      le_of_tendsto' hlim fun n => h (f n) fun x => by rw [hf]; positivity
    have heq : (fun x => K.indicator (fun _ => (1 : ℝ)) x * φ x) = K.indicator φ := by
      ext x; by_cases hx : x ∈ K <;> simp [hx]
    rwa [heq, integral_indicator hK.measurableSet] at hle
  -- Step 2: contradiction via inner regularity
  have hA : ∀ n : ℕ, μ {x | 1 / ((n : ℝ) + 1) < φ x} = 0 := by
    intro n
    by_contra hn
    have hAm : MeasurableSet {x | 1 / ((n : ℝ) + 1) < φ x} :=
      measurableSet_lt measurable_const hφm
    obtain ⟨K, hKA, hKc, hKlt⟩ := hAm.exists_isClosed_lt_add (measure_ne_top μ _) hn
    have hK0 : μ K ≠ 0 := by
      intro h0
      rw [h0, zero_add] at hKlt
      exact lt_irrefl _ hKlt
    have h1 : 1 / ((n : ℝ) + 1) * μ.real K ≤ ∫ x in K, φ x ∂μ := by
      have := setIntegral_ge_of_const_le_real (μ := μ) (c := 1 / ((n : ℝ) + 1))
        hKc.measurableSet (measure_ne_top μ K) (fun x hx => (hKA hx).le) hφ.integrableOn
      linarith
    have h2 : 0 < μ.real K := by
      rw [Measure.real]
      exact ENNReal.toReal_pos hK0 (measure_ne_top μ K)
    have h3 := hclosed K hKc
    have h4 : 0 < 1 / ((n : ℝ) + 1) * μ.real K := by positivity
    linarith
  have hU : {x | 0 < φ x} = ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) < φ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      exact lt_trans (by positivity) hn
  rw [ae_iff]
  have : {x | ¬ φ x ≤ 0} = {x | 0 < φ x} := by ext x; simp
  rw [this, hU]
  exact measure_iUnion_null hA

end StochOptCoupling


open MeasureTheory Filter Topology TopologicalSpace

namespace StochOptCoupling

/-- Integral of a function of the second coordinate against a measure on `X × X`. -/
lemma integral_comp_snd_sub_fst {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {g : X → ℝ} (hg : Continuous g) (π : Measure (X × X)) [IsFiniteMeasure π] :
    ∫ p, (g p.2 - g p.1) ∂π = ∫ x, g x ∂(π.map Prod.snd) - ∫ x, g x ∂(π.map Prod.fst) := by
  rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
    integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  exact integral_sub (integrable_of_continuous (hg.comp continuous_snd) π)
    (integrable_of_continuous (hg.comp continuous_fst) π)

/-- **Separation lemma.** If a continuous `k` is monotone for `⪯_C` (i.e. `ν ⪯_C μ` implies
`∫ k dν ≤ ∫ k dμ`), then `k ∈ C`. -/
theorem mem_of_forall_stochLE {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C) {k : X → ℝ}
    (hk : Continuous k)
    (h : ∀ μ ν : ProbabilityMeasure X, StochLE C (ν : Measure X) (μ : Measure X) →
      ∫ x, k x ∂(ν : Measure X) ≤ ∫ x, k x ∂(μ : Measure X)) : k ∈ C := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · have : k = fun _ => 0 := funext fun x => isEmptyElim x
    rw [this]; exact hC.const_mem 0
  have h0 : (0 : X → ℝ) ∈ C := hC.const_mem 0
  let S : C(X × X, ℝ) → Set ℝ := fun F =>
    {c | ∃ g ∈ C, Continuous g ∧ ∀ p : X × X, F p ≤ c + g p.2 - g p.1}
  have hne : ∀ F, (S F).Nonempty := by
    intro F
    refine ⟨‖F‖, 0, h0, continuous_const, fun p => ?_⟩
    simp only [Pi.zero_apply, sub_zero, add_zero]
    exact (le_abs_self _).trans (F.norm_coe_le_norm p)
  have hlow : ∀ F, ∀ c ∈ S F, F (x0, x0) ≤ c := by
    rintro F c ⟨g, -, -, hg⟩
    simpa using hg (x0, x0)
  have hbdd : ∀ F, BddBelow (S F) := fun F => ⟨F (x0, x0), hlow F⟩
  have hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G) := by
    rintro F G a b ⟨g, hg, hgc, hFg⟩ ⟨g', hg', hgc', hGg⟩
    refine ⟨g + g', hC.add_mem g hg g' hg', hgc.add hgc', fun p => ?_⟩
    simp only [ContinuousMap.add_apply, Pi.add_apply]
    linarith [hFg p, hGg p]
  have hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F) := by
    rintro c hc F a ⟨g, hg, hgc, hFg⟩
    refine ⟨c • g, hC.smul_mem g hg c hc.le, hgc.const_smul c, fun p => ?_⟩
    simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hFg p]
  have hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F := by
    rintro c hc F a ⟨g, hg, hgc, hFg⟩
    refine ⟨c⁻¹ • g, hC.smul_mem g hg _ (inv_nonneg.2 hc.le), hgc.const_smul _, fun p => ?_⟩
    have h1 := hFg p
    simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    have e : c⁻¹ * (a + g p.2 - g p.1) = a / c + c⁻¹ * g p.2 - c⁻¹ * g p.1 := by
      rw [div_eq_inv_mul]; ring
    linarith
  obtain ⟨N_hom, N_add⟩ := sInf_sublinear S hne hbdd hadd hsmul hsmul'
  let N : C(X × X, ℝ) → ℝ := fun F => sInf (S F)
  have N_nonpos : ∀ F : C(X × X, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0 := by
    intro F hF
    refine csInf_le (hbdd F) ⟨0, h0, continuous_const, fun p => ?_⟩
    simpa using hF p
  have N_one : N 1 ≤ 1 := csInf_le (hbdd 1) ⟨0, h0, continuous_const, fun p => by simp⟩
  have N_neg_one : N (-1) ≤ -1 :=
    csInf_le (hbdd (-1)) ⟨0, h0, continuous_const, fun p => by simp⟩
  have N_zero : 0 ≤ N 0 := le_csInf (hne 0) fun c hc => by simpa using hlow 0 c hc
  have N_zero' : N 0 = 0 := le_antisymm (N_nonpos 0 fun _ => le_rfl) N_zero
  let D : C(X × X, ℝ) := ⟨fun p => k p.2 - k p.1, (hk.comp continuous_snd).sub
    (hk.comp continuous_fst)⟩
  have H : ∀ c : ℝ, c • D = 0 → (RingHom.id ℝ) c • N D = 0 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have : D = 0 := (smul_eq_zero.1 hc).resolve_left hc0
      simp [this, N_zero']
  let ℓ : C(X × X, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' D (N D) H
  have hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have := LinearPMap.mkSpanSingleton'_apply D (N D) H c hz
    simp only [RingHom.id_apply, smul_eq_mul] at this
    rw [this]
    exact mkSpan_le N N_hom N_add N_zero D c
  obtain ⟨π, hπ, hle, heq⟩ :=
    exists_prob_of_sublinear N N_hom N_add N_nonpos N_one N_neg_one ℓ hℓ
  have hD : ∫ p, D p ∂π = N D := by
    have := heq ⟨D, Submodule.mem_span_singleton_self D⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton'_apply_self D (N D) H _
  by_cases hND : N D ≤ 0
  · -- `k` is a uniform limit of members of `C`
    have key : ∀ n : ℕ, ∃ g, g ∈ C ∧ Continuous g ∧
        ∀ p : X × X, D p ≤ 1 / ((n : ℝ) + 1) + g p.2 - g p.1 := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨a, ⟨g, hg, hgc, hFg⟩, ha⟩ := exists_lt_of_csInf_lt (hne D) (hND.trans_lt hpos)
      exact ⟨g, hg, hgc, fun p => (hFg p).trans (by linarith)⟩
    choose g hg hgc hgD using key
    let u : ℕ → X → ℝ := fun n x => g n x + (k x0 - g n x0)
    refine hC.closed_cont u k (fun n => ⟨hC.add_mem _ (hg n) _ (hC.const_mem _),
      (hgc n).add continuous_const⟩) ?_
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop n0] with n hn x
    have h1 := hgD n (x0, x)
    have h2 := hgD n (x, x0)
    simp only [ContinuousMap.coe_mk, D] at h1 h2
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n0 : ℝ) + 1) := by
      gcongr
    rw [Real.dist_eq, abs_lt]
    simp only [u]
    constructor <;> linarith
  · exfalso
    push Not at hND
    let μ : ProbabilityMeasure X := ⟨π.map Prod.fst, Measure.isProbabilityMeasure_map
      measurable_fst.aemeasurable⟩
    let ν : ProbabilityMeasure X := ⟨π.map Prod.snd, Measure.isProbabilityMeasure_map
      measurable_snd.aemeasurable⟩
    have hle' : StochLE C (ν : Measure X) (μ : Measure X) := by
      refine stochLE_of_continuous hC fun g hg hgc => ?_
      let G : C(X × X, ℝ) := ⟨fun p => g p.2 - g p.1, (hgc.comp continuous_snd).sub
        (hgc.comp continuous_fst)⟩
      have h1 : ∫ p, G p ∂π ≤ 0 :=
        (hle G).trans (csInf_le (hbdd G) (show (0 : ℝ) ∈ S G from
          ⟨g, hg, hgc, fun p => by simp [G]⟩))
      have h2 := integral_comp_snd_sub_fst hgc π
      simp only [ContinuousMap.coe_mk, G] at h1
      change ∫ x, g x ∂(π.map Prod.snd) ≤ ∫ x, g x ∂(π.map Prod.fst)
      linarith
    have h1 := h μ ν hle'
    have h2 := integral_comp_snd_sub_fst hk π
    simp only [ContinuousMap.coe_mk, D] at hD
    change ∫ x, k x ∂(π.map Prod.snd) ≤ ∫ x, k x ∂(π.map Prod.fst) at h1
    linarith

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped BoundedContinuousFunction

namespace StochOptCoupling

/-- Running minimum of a sequence of functions. -/
noncomputable def runMin {X : Type*} (f : ℕ → X → ℝ) : ℕ → X → ℝ
  | 0 => f 0
  | n + 1 => fun y => min (runMin f n y) (f (n + 1) y)

lemma runMin_mem {X : Type*} {C : Set (X → ℝ)} (hmin : MinClosed C) {f : ℕ → X → ℝ}
    (hf : ∀ n, f n ∈ C) : ∀ n, runMin f n ∈ C
  | 0 => hf 0
  | n + 1 => hmin _ (runMin_mem hmin hf n) _ (hf (n + 1))

lemma runMin_antitone {X : Type*} (f : ℕ → X → ℝ) : Antitone (runMin f) :=
  antitone_nat_of_succ_le fun _ _ => min_le_left _ _

lemma runMin_le {X : Type*} (f : ℕ → X → ℝ) : ∀ n y, runMin f n y ≤ f n y
  | 0, _ => le_rfl
  | _ + 1, _ => min_le_right _ _

lemma le_runMin {X : Type*} (f : ℕ → X → ℝ) (y : X) (c : ℝ) (h : ∀ k, c ≤ f k y) :
    ∀ n, c ≤ runMin f n y
  | 0 => h 0
  | n + 1 => le_min (le_runMin f y c h n) (h (n + 1))

/-- Under min-closure, the infimum over `x` of the sections `G(x, ·)` of a continuous `G` with all
sections in `C` lies in `C` (taken over a dense sequence). -/
lemma iInf_sections_mem {X : Type*} [TopologicalSpace X] [CompactSpace X] [SeparableSpace X]
    [Nonempty X] {C : Set (X → ℝ)} (hC : IsTestCone C) (hmin : MinClosed C) (G : C(X × X, ℝ))
    (hG : ∀ x, (fun y => G (x, y)) ∈ C) :
    ∃ Gh : X → ℝ, Gh ∈ C ∧ (∀ x y, Gh y ≤ G (x, y)) ∧
      ∀ f : X → ℝ, (∀ x y, f y ≤ G (x, y)) → ∀ y, f y ≤ Gh y := by
  obtain ⟨u, hu⟩ := exists_dense_seq X
  let f : ℕ → X → ℝ := fun k y => G (u k, y)
  have hbdd : ∀ y, BddBelow (Set.range fun k => f k y) :=
    fun y => ⟨-‖G‖, by
      rintro _ ⟨k, rfl⟩
      exact neg_le_of_abs_le ((Real.norm_eq_abs _).symm ▸ G.norm_coe_le_norm _)⟩
  let Gh : X → ℝ := fun y => ⨅ k, f k y
  have hlim : ∀ y, Tendsto (fun n => runMin f n y) atTop (𝓝 (Gh y)) := by
    intro y
    have hanti : Antitone fun n => runMin f n y := fun a b hab => runMin_antitone f hab y
    have hb : BddBelow (Set.range fun n => runMin f n y) := by
      obtain ⟨c, hc⟩ := hbdd y
      exact ⟨c, by rintro _ ⟨n, rfl⟩; exact le_runMin f y c (fun k => hc ⟨k, rfl⟩) n⟩
    have := tendsto_atTop_ciInf hanti hb
    convert this using 2
    apply le_antisymm
    · exact le_ciInf fun n => le_runMin f y _ (fun k => ciInf_le (hbdd y) k) n
    · exact le_ciInf fun k => (ciInf_le hb k).trans (runMin_le f k y)
  have hGh_le : ∀ x y, Gh y ≤ G (x, y) := by
    intro x y
    have hcl : IsClosed {x' | Gh y ≤ G (x', y)} :=
      isClosed_le continuous_const (G.continuous.comp (Continuous.prodMk_left y))
    have hsub : Set.range u ⊆ {x' | Gh y ≤ G (x', y)} := by
      rintro _ ⟨k, rfl⟩
      exact ciInf_le (hbdd y) k
    have := hcl.closure_subset_iff.2 hsub
    rw [hu.closure_range] at this
    exact this (Set.mem_univ x)
  refine ⟨Gh, ?_, hGh_le, fun f' hf' y => le_ciInf fun k => hf' (u k) y⟩
  refine hC.closed_dec (runMin f) Gh (runMin_mem hmin fun k => hG (u k)) (runMin_antitone f)
    ⟨‖G‖, fun y => ?_⟩ hlim
  obtain ⟨x0⟩ := ‹Nonempty X›
  have h1 : Gh y ≤ G (x0, y) := hGh_le x0 y
  have h2 : -‖G‖ ≤ Gh y := le_ciInf fun k =>
    neg_le_of_abs_le ((Real.norm_eq_abs _).symm ▸ G.norm_coe_le_norm _)
  have h3 : G (x0, y) ≤ ‖G‖ := (le_abs_self _).trans (G.norm_coe_le_norm _)
  rw [abs_le]; constructor <;> linarith

/-- **Order-preserving couplings under min-closure** ((a) ⇒ (c) of Theorem 1). -/
theorem coupling_of_minClosed {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C)
    (hmin : MinClosed C) : AdmitsOrderPreservingCouplings C := by
  classical
  intro μ ν hνμ
  rcases isEmpty_or_nonempty X with hX | hX
  · exfalso
    have := measure_univ (μ := (μ : Measure X))
    rw [Set.univ_eq_empty_iff.mpr hX, measure_empty] at this
    exact zero_ne_one this
  -- the sublinear functional
  let S : C(X × X, ℝ) → Set ℝ := fun F =>
    {a | ∃ G : C(X × X, ℝ), (∀ x, (fun y => G (x, y)) ∈ C) ∧ (∀ p, F p ≤ G p) ∧
      a = ∫ x, G (x, x) ∂(μ : Measure X)}
  have hdiag : ∀ G : C(X × X, ℝ), Continuous fun x : X => G (x, x) :=
    fun G => G.continuous.comp (continuous_id.prodMk continuous_id)
  have hne : ∀ F, (S F).Nonempty := by
    intro F
    refine ⟨_, ContinuousMap.const _ ‖F‖, fun x => hC.const_mem _, fun p => ?_, rfl⟩
    exact (le_abs_self _).trans (F.norm_coe_le_norm p)
  have hlow : ∀ F, ∀ a ∈ S F, ∫ x, F (x, x) ∂(μ : Measure X) ≤ a := by
    rintro F a ⟨G, -, hFG, rfl⟩
    exact integral_mono (integrable_of_continuous (hdiag F) _)
      (integrable_of_continuous (hdiag G) _) fun x => hFG (x, x)
  have hbdd : ∀ F, BddBelow (S F) := fun F => ⟨_, hlow F⟩
  have hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G) := by
    rintro F G a b ⟨G1, hG1, hFG1, rfl⟩ ⟨G2, hG2, hFG2, rfl⟩
    refine ⟨G1 + G2, fun x => hC.add_mem _ (hG1 x) _ (hG2 x), fun p => ?_, ?_⟩
    · simp only [ContinuousMap.add_apply]; linarith [hFG1 p, hFG2 p]
    · simp only [ContinuousMap.add_apply]
      exact (integral_add (integrable_of_continuous (hdiag G1) _)
        (integrable_of_continuous (hdiag G2) _)).symm
  have hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F) := by
    rintro c hc F a ⟨G, hG, hFG, rfl⟩
    refine ⟨c • G, fun x => hC.smul_mem _ (hG x) c hc.le, fun p => ?_, ?_⟩
    · simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hFG p) hc.le
    · simp only [ContinuousMap.smul_apply, smul_eq_mul]
      exact (integral_const_mul c _).symm
  have hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F := by
    rintro c hc F a ⟨G, hG, hFG, rfl⟩
    refine ⟨c⁻¹ • G, fun x => hC.smul_mem _ (hG x) _ (inv_nonneg.2 hc.le), fun p => ?_, ?_⟩
    · have h1 := hFG p
      simp only [ContinuousMap.smul_apply, smul_eq_mul] at h1 ⊢
      rw [le_inv_mul_iff₀ hc]
      exact h1
    · simp only [ContinuousMap.smul_apply, smul_eq_mul]
      rw [integral_const_mul, div_eq_inv_mul]
  obtain ⟨N_hom, N_add⟩ := sInf_sublinear S hne hbdd hadd hsmul hsmul'
  let N : C(X × X, ℝ) → ℝ := fun F => sInf (S F)
  have hmemS : ∀ F G : C(X × X, ℝ), (∀ x, (fun y => G (x, y)) ∈ C) → (∀ p, F p ≤ G p) →
      N F ≤ ∫ x, G (x, x) ∂(μ : Measure X) :=
    fun F G hG hFG => csInf_le (hbdd F) ⟨G, hG, hFG, rfl⟩
  have N_nonpos : ∀ F : C(X × X, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0 := by
    intro F hF
    have := hmemS F 0 (fun x => by simpa using hC.const_mem 0) hF
    simpa using this
  have N_one : N 1 ≤ 1 := by
    have := hmemS 1 1 (fun x => by simpa using hC.const_mem 1) (fun p => le_rfl)
    simpa using this
  have N_neg_one : N (-1) ≤ -1 := by
    have := hmemS (-1) (-1) (fun x => by simpa using hC.const_mem (-1)) (fun p => le_rfl)
    simpa using this
  -- the linear functional `f(y) ↦ ∫ f dν`
  let φ : C(X, ℝ) →ₗ[ℝ] C(X × X, ℝ) :=
    { toFun := fun f => f.comp ContinuousMap.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : ∀ f p, φ f p = f p.2 := fun _ _ => rfl
  have hinj : Function.Injective φ := by
    intro f f' h
    ext y
    have := congrArg (fun F : C(X × X, ℝ) => F (y, y)) h
    simpa [hφ] using this
  let νL : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂(ν : Measure X)
      map_add' := fun f g => integral_add (integrable_of_continuous f.continuous _)
        (integrable_of_continuous g.continuous _)
      map_smul' := fun c f => integral_const_mul c _ }
  let ℓ : C(X × X, ℝ) →ₗ.[ℝ] ℝ :=
    { domain := LinearMap.range φ
      toFun := νL ∘ₗ (LinearEquiv.ofInjective φ hinj).symm.toLinearMap }
  have hℓφ : ∀ f : C(X, ℝ), ∀ h, ℓ ⟨φ f, h⟩ = ∫ x, f x ∂(ν : Measure X) := by
    intro f h
    have : (LinearEquiv.ofInjective φ hinj).symm ⟨φ f, h⟩ = f := by
      rw [LinearEquiv.symm_apply_eq]
      ext1
      simp
    change νL ((LinearEquiv.ofInjective φ hinj).symm ⟨φ f, h⟩) = _
    rw [this]
    rfl
  have hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F := by
    rintro ⟨z, hz⟩
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hz
    rw [hℓφ]
    refine le_csInf (hne _) ?_
    rintro a ⟨G, hG, hFG, rfl⟩
    obtain ⟨Gh, hGhC, hGh_le, hle_Gh⟩ := iInf_sections_mem hC hmin G hG
    have hf : ∀ y, f y ≤ Gh y := hle_Gh f (fun x y => hFG (x, y)) 
    calc ∫ x, f x ∂(ν : Measure X) ≤ ∫ x, Gh x ∂(ν : Measure X) :=
          integral_mono (integrable_of_continuous f.continuous _)
            (hC.integrable_of_mem hGhC _) hf
      _ ≤ ∫ x, Gh x ∂(μ : Measure X) := hνμ Gh hGhC
      _ ≤ ∫ x, G (x, x) ∂(μ : Measure X) :=
          integral_mono (hC.integrable_of_mem hGhC _) (integrable_of_continuous (hdiag G) _)
            fun x => hGh_le x x
  obtain ⟨π, hπ, hle, heq⟩ :=
    exists_prob_of_sublinear N N_hom N_add N_nonpos N_one N_neg_one ℓ hℓ
  -- marginals
  have hsnd : π.map Prod.snd = (ν : Measure X) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    have h1 := heq ⟨φ f.toContinuousMap, ⟨_, rfl⟩⟩
    have h2 := hℓφ f.toContinuousMap ⟨_, rfl⟩
    rw [h2] at h1
    simpa [hφ] using h1
  have hfst : π.map Prod.fst = (μ : Measure X) := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
    let A : C(X × X, ℝ) := f.toContinuousMap.comp ContinuousMap.fst
    have h1 := (hle A).trans (hmemS A A (fun x => hC.const_mem (f x)) (fun p => le_rfl))
    have h2 := (hle (-A)).trans (hmemS (-A) (-A) (fun x => hC.const_mem (-f x))
      (fun p => le_rfl))
    have e1 : ∫ y, A y ∂π = ∫ p, f p.1 ∂π := rfl
    have e2 : ∫ y, (-A) y ∂π = -∫ p, f p.1 ∂π := by
      rw [← integral_neg]; rfl
    have e3 : ∫ x, A (x, x) ∂(μ : Measure X) = ∫ x, f x ∂(μ : Measure X) := rfl
    have e4 : ∫ x, (-A) (x, x) ∂(μ : Measure X) = -∫ x, f x ∂(μ : Measure X) := by
      rw [← integral_neg]; rfl
    rw [e1, e3] at h1
    rw [e2, e4] at h2
    linarith
  -- the order-preserving constraint
  have hcond : ∀ g ∈ C, Continuous g → ∀ h : C(X, ℝ), (∀ x, 0 ≤ h x) →
      ∫ p, h p.1 * (g p.2 - g p.1) ∂π ≤ 0 := by
    intro g hg hgc h hh
    let F : C(X × X, ℝ) := ⟨fun p => h p.1 * (g p.2 - g p.1),
      (h.continuous.comp continuous_fst).mul ((hgc.comp continuous_snd).sub
        (hgc.comp continuous_fst))⟩
    have hsec : ∀ x, (fun y => F (x, y)) ∈ C := by
      intro x
      have e : (fun y => F (x, y)) = h x • g + (fun _ => -(h x * g x)) := by
        ext y; simp [F]; ring
      rw [e]
      exact hC.add_mem _ (hC.smul_mem _ hg _ (hh x)) _ (hC.const_mem _)
    have := (hle F).trans (hmemS F F hsec fun p => le_rfl)
    simpa [F] using this
  -- disintegration
  let κ : Kernel X X := π.condKernel
  have hπeq : (μ : Measure X) ⊗ₘ κ = π := by
    have := Measure.disintegrate π π.condKernel
    rwa [Measure.fst, hfst] at this
  have hν : (ν : Measure X) = κ ∘ₘ (μ : Measure X) := by
    rw [← hsnd, ← hπeq, ← Measure.snd, Measure.snd_compProd]
  -- a.e. condition for continuous members
  have hae : ∀ g ∈ C, Continuous g → ∀ᵐ x ∂(μ : Measure X), ∫ y, g y ∂(κ x) ≤ g x := by
    intro g hg hgc
    have hm : Measurable fun x => ∫ y, g y ∂(κ x) - g x :=
      ((hgc.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable).sub
        hgc.measurable
    obtain ⟨B, hB⟩ : ∃ B, ∀ x, |g x| ≤ B := (hC.bddUSC g hg).2
    have hκB : ∀ x, |∫ y, g y ∂(κ x)| ≤ B := by
      intro x
      rw [← Real.norm_eq_abs]
      have := norm_integral_le_of_norm_le_const (μ := κ x) (f := g) (C := B)
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
      simpa using this
    have hint : Integrable (fun x => ∫ y, g y ∂(κ x) - g x) (μ : Measure X) := by
      refine Integrable.of_bound hm.aestronglyMeasurable (B + B)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hκB x) (hB x))
    have key := ae_nonpos_of_forall_integral_mul_nonpos (μ : Measure X) hm hint ?_
    · filter_upwards [key] with x hx
      linarith
    · intro h hh
      have hF : Integrable (fun p : X × X => h p.1 * (g p.2 - g p.1))
          ((μ : Measure X) ⊗ₘ κ) := by
        rw [hπeq]
        exact integrable_of_continuous ((h.continuous.comp continuous_fst).mul
          ((hgc.comp continuous_snd).sub (hgc.comp continuous_fst))) π
      have h1 := Measure.integral_compProd hF
      rw [hπeq] at h1
      have h2 := hcond g hg hgc h.toContinuousMap hh
      have h3 : ∀ x, ∫ y, h x * (g y - g x) ∂(κ x) = h x * (∫ y, g y ∂(κ x) - g x) := by
        intro x
        rw [integral_const_mul, integral_sub (integrable_of_continuous hgc _)
          (integrable_const _)]
        simp
      simp only [h3] at h1
      simp only [BoundedContinuousFunction.coe_toContinuousMap] at h2
      linarith
  -- countable dense family of continuous members of `C`
  let D0 : Set C(X, ℝ) := {g | (g : X → ℝ) ∈ C}
  obtain ⟨T, hTD, hTc, hDT⟩ := (IsSeparable.of_separableSpace D0).exists_countable_dense_subset
  have haeT : ∀ᵐ x ∂(μ : Measure X), ∀ d ∈ T, ∫ y, d y ∂(κ x) ≤ d x :=
    (ae_ball_iff hTc).2 fun d hd => hae d (hTD hd) d.continuous
  have hgood : ∀ x, (∀ d ∈ T, ∫ y, d y ∂(κ x) ≤ d x) →
      StochLE C (κ x) (Measure.dirac x) := by
    intro x hx
    refine stochLE_of_continuous hC fun g hg hgc => ?_
    rw [integral_dirac]
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hgD : (⟨g, hgc⟩ : C(X, ℝ)) ∈ closure T := hDT hg
    obtain ⟨d, hdT, hdist⟩ := Metric.mem_closure_iff.1 hgD (ε / 2) (by positivity)
    have hpt : ∀ y, |g y - d y| < ε / 2 := fun y =>
      (ContinuousMap.dist_apply_le_dist (f := ⟨g, hgc⟩) (g := d) y).trans_lt hdist
    have h1 : ∫ y, g y ∂(κ x) ≤ ∫ y, (d y + ε / 2) ∂(κ x) :=
      integral_mono (integrable_of_continuous hgc _)
        (integrable_of_continuous (d.continuous.add continuous_const) _)
        fun y => by linarith [(abs_lt.1 (hpt y)).2]
    rw [integral_add (integrable_of_continuous d.continuous _) (integrable_const _)] at h1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    have h2 := hx d hdT
    have h3 := (abs_lt.1 (hpt x)).1
    linarith
  have hbad : (μ : Measure X) {x | ¬ StochLE C (κ x) (Measure.dirac x)} = 0 := by
    rw [← ae_iff]
    filter_upwards [haeT] with x hx using hgood x hx
  obtain ⟨T', hT'sub, hT'm, hT'0⟩ := exists_measurable_superset_of_null hbad
  let P : Kernel X X := Kernel.piecewise hT'm (Kernel.deterministic id measurable_id) κ
  refine ⟨P, inferInstance, ?_, fun x => ?_⟩
  · rw [hν]
    apply Measure.comp_congr
    have : ∀ᵐ x ∂(μ : Measure X), x ∉ T' := by
      rw [ae_iff]; simpa using hT'0
    filter_upwards [this] with x hx
    simp [P, Kernel.piecewise_apply, hx]
  · by_cases hx : x ∈ T'
    · simp only [P, Kernel.piecewise_apply, hx, if_true, Kernel.deterministic_apply, id]
      exact fun g _ => le_rfl
    · have : x ∉ {x | ¬ StochLE C (κ x) (Measure.dirac x)} := fun h => hx (hT'sub h)
      simp only [Set.mem_ofPred_eq, not_not] at this
      simpa [P, Kernel.piecewise_apply, hx] using this

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section Mix
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma integral_isMix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ μ' ρ : ProbabilityMeasure X}
    (h : IsMix t μ μ' ρ) {g : X → ℝ} (hg : Integrable g (μ : Measure X))
    (hg' : Integrable g (μ' : Measure X)) :
    ∫ x, g x ∂(ρ : Measure X) =
      t * ∫ x, g x ∂(μ : Measure X) + (1 - t) * ∫ x, g x ∂(μ' : Measure X) := by
  rw [h, integral_add_measure (hg.smul_measure ENNReal.ofReal_ne_top)
    (hg'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (by linarith [ht.2])]
  simp [smul_eq_mul]

lemma exists_isMix {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ μ' : ProbabilityMeasure X) :
    ∃ ρ, IsMix t μ μ' ρ := by
  refine ⟨⟨ENNReal.ofReal t • (μ : Measure X) + ENNReal.ofReal (1 - t) • (μ' : Measure X),
    ⟨?_⟩⟩, rfl⟩
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
  simp

lemma isMix_self (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ : ProbabilityMeasure X) :
    IsMix t μ μ μ := by
  unfold IsMix
  rw [← add_smul, ← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
  simp

lemma isMix_comp {t : ℝ} {μ μ' ρ : ProbabilityMeasure X} (h : IsMix t μ μ' ρ)
    (P : Kernel X X) :
    P ∘ₘ (ρ : Measure X) = ENNReal.ofReal t • (P ∘ₘ (μ : Measure X)) +
      ENNReal.ofReal (1 - t) • (P ∘ₘ (μ' : Measure X)) := by
  rw [h, Measure.comp_add, Measure.comp_smul, Measure.comp_smul]

/-- The composition of a probability measure with a Markov kernel, as a probability measure. -/
noncomputable def compPM (P : Kernel X X) [IsMarkovKernel P] (μ : ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨P ∘ₘ (μ : Measure X), inferInstance⟩

@[simp] lemma compPM_coe (P : Kernel X X) [IsMarkovKernel P] (μ : ProbabilityMeasure X) :
    (compPM P μ : Measure X) = P ∘ₘ (μ : Measure X) := rfl

lemma isMix_compPM {t : ℝ} {μ μ' ρ : ProbabilityMeasure X} (h : IsMix t μ μ' ρ)
    (P : Kernel X X) [IsMarkovKernel P] : IsMix t (compPM P μ) (compPM P μ') (compPM P ρ) :=
  isMix_comp h P

end Mix

section Kernel
variable {X : Type*} [MeasurableSpace X]

lemma integral_comp_kernel (μ : Measure X) [IsFiniteMeasure μ] (P : Kernel X X)
    [IsMarkovKernel P] {g : X → ℝ} (hg : Measurable g) (hb : ∃ B, ∀ x, |g x| ≤ B) :
    ∫ y, g y ∂(P ∘ₘ μ) = ∫ x, ∫ y, g y ∂(P x) ∂μ := by
  obtain ⟨B, hB⟩ := hb
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
    hg.aestronglyMeasurable]
  refine Measure.integral_compProd (f := fun p : X × X => g p.2) ?_
  exact Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable B
    (Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hB p.2)

lemma measurable_integral_kernel (P : Kernel X X) {g : X → ℝ} (hg : Measurable g) :
    Measurable fun x => ∫ y, g y ∂(P x) :=
  (hg.stronglyMeasurable.integral_kernel (κ := P)).measurable

lemma abs_integral_kernel_le (P : Kernel X X) [IsMarkovKernel P] {g : X → ℝ} {B : ℝ}
    (hB : ∀ x, |g x| ≤ B) (x : X) : |∫ y, g y ∂(P x)| ≤ B := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := P x) (f := g) (C := B)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  simpa using this

end Kernel

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

lemma IsBddUSC.measurable {f : X → ℝ} (hf : IsBddUSC f) : Measurable f :=
  hf.1.measurable

lemma IsBddUSC.integrable {f : X → ℝ} (hf : IsBddUSC f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨B, hB⟩ := hf.2
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

lemma abs_integral_le_of_bdd {f : X → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (μ : ProbabilityMeasure X) :
    |∫ x, f x ∂(μ : Measure X)| ≤ B := by
  rw [← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := (μ : Measure X)) (f := f) (C := B)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  simpa using this

lemma mem_orbit_self (C : Set (X → ℝ)) (μ : ProbabilityMeasure X) : μ ∈ orbit C μ :=
  fun _ _ => le_rfl

lemma bddAbove_values {C : Set (X → ℝ)} {f : X → ℝ} (hf : ∃ B, ∀ x, |f x| ≤ B)
    (μ : ProbabilityMeasure X) :
    BddAbove ((fun ν : ProbabilityMeasure X => ∫ x, f x ∂(ν : Measure X)) '' orbit C μ) := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, by rintro _ ⟨ν, -, rfl⟩; exact (le_abs_self _).trans (abs_integral_le_of_bdd hB ν)⟩

lemma le_valueFn {C : Set (X → ℝ)} {f : X → ℝ} (hf : ∃ B, ∀ x, |f x| ≤ B)
    {μ ν : ProbabilityMeasure X} (hν : ν ∈ orbit C μ) :
    ∫ x, f x ∂(ν : Measure X) ≤ valueFn C f μ :=
  le_csSup (bddAbove_values hf μ) ⟨ν, hν, rfl⟩

lemma valueFn_le {C : Set (X → ℝ)} {f : X → ℝ} {μ : ProbabilityMeasure X} {c : ℝ}
    (h : ∀ ν ∈ orbit C μ, ∫ x, f x ∂(ν : Measure X) ≤ c) : valueFn C f μ ≤ c :=
  csSup_le ⟨_, μ, mem_orbit_self C μ, rfl⟩ (by rintro _ ⟨ν, hν, rfl⟩; exact h ν hν)

lemma exists_lt_valueFn {C : Set (X → ℝ)} {f : X → ℝ} (μ : ProbabilityMeasure X) {ε : ℝ}
    (hε : 0 < ε) : ∃ ν ∈ orbit C μ, valueFn C f μ - ε < ∫ x, f x ∂(ν : Measure X) := by
  obtain ⟨_, ⟨ν, hν, rfl⟩, h⟩ := exists_lt_of_lt_csSup
    (⟨_, μ, mem_orbit_self C μ, rfl⟩ : ((fun ν : ProbabilityMeasure X =>
      ∫ x, f x ∂(ν : Measure X)) '' orbit C μ).Nonempty) (sub_lt_self (valueFn C f μ) hε)
  exact ⟨ν, hν, h⟩

lemma valueFn_eq_of_mem_solSet {C : Set (X → ℝ)} {f : X → ℝ} {μ ν : ProbabilityMeasure X}
    (h : ν ∈ solSet C f μ) : valueFn C f μ = ∫ x, f x ∂(ν : Measure X) :=
  le_antisymm (valueFn_le h.2) (le_csSup ⟨∫ x, f x ∂(ν : Measure X), by
    rintro _ ⟨η, hη, rfl⟩; exact h.2 η hη⟩ ⟨ν, h.1, rfl⟩)

/-- Mixtures of ordered pairs are ordered. -/
lemma mix_mem_orbit [PseudoMetrizableSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {μ μ' ρ ν ν' η : ProbabilityMeasure X} (hρ : IsMix t μ μ' ρ)
    (hη : IsMix t ν ν' η) (hν : ν ∈ orbit C μ) (hν' : ν' ∈ orbit C μ') : η ∈ orbit C ρ := by
  intro g hg
  rw [integral_isMix ht hη (hC.integrable_of_mem hg _) (hC.integrable_of_mem hg _),
    integral_isMix ht hρ (hC.integrable_of_mem hg _) (hC.integrable_of_mem hg _)]
  have h1 := hν g hg
  have h2 := hν' g hg
  have h3 : 0 ≤ 1 - t := by linarith [ht.2]
  nlinarith [ht.1]

/-- A kernel improving pointwise in the `C`-order maps `μ` below `μ`. -/
lemma stochLE_comp [PseudoMetrizableSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C)
    (μ : Measure X) [IsFiniteMeasure μ] (P : Kernel X X) [IsMarkovKernel P]
    (hP : ∀ᵐ x ∂μ, StochLE C (P x) (Measure.dirac x)) : StochLE C (P ∘ₘ μ) μ := by
  intro g hg
  have hgm := hC.measurable_of_mem hg
  obtain ⟨B, hB⟩ := (hC.bddUSC g hg).2
  rw [integral_comp_kernel μ P hgm ⟨B, hB⟩]
  refine integral_mono_ae (Integrable.of_bound (measurable_integral_kernel P hgm).aestronglyMeasurable
    B (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact abs_integral_kernel_le P hB x))
    (hC.integrable_of_mem hg μ) ?_
  filter_upwards [hP] with x hx
  have := hx g hg
  rwa [integral_dirac' _ _ hgm.stronglyMeasurable] at this

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- (c) ⇒ (b): order-preserving couplings make every value function affine. -/
theorem valueFn_affine_of_coupling [PseudoMetrizableSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) (hcoup : AdmitsOrderPreservingCouplings C) {f : X → ℝ}
    (hf : IsBddUSC f) : IsMixAffine (valueFn C f) := by
  intro μ μ' ρ t ht hρ
  apply le_antisymm
  · apply valueFn_le
    intro ν hν
    obtain ⟨P, hPm, hνeq, hP⟩ := hcoup ρ ν hν
    have h1 : compPM P μ ∈ orbit C μ := stochLE_comp hC μ P (ae_of_all _ hP)
    have h2 : compPM P μ' ∈ orbit C μ' := stochLE_comp hC μ' P (ae_of_all _ hP)
    have hmix : IsMix t (compPM P μ) (compPM P μ') ν := by
      unfold IsMix; rw [hνeq]; exact isMix_comp hρ P
    rw [integral_isMix ht hmix (hf.integrable _) (hf.integrable _)]
    have h3 := le_valueFn hf.2 h1
    have h4 := le_valueFn hf.2 h2
    have h5 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith [ht.1]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ν, hν, hνlt⟩ := exists_lt_valueFn (C := C) (f := f) μ hε
    obtain ⟨ν', hν', hν'lt⟩ := exists_lt_valueFn (C := C) (f := f) μ' hε
    obtain ⟨η, hη⟩ := exists_isMix ht ν ν'
    have h1 := le_valueFn hf.2 (mix_mem_orbit hC ht hρ hη hν hν')
    rw [integral_isMix ht hη (hf.integrable _) (hf.integrable _)] at h1
    have h5 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith [ht.1]

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Min-closure follows from min-closure on continuous members. -/
lemma minClosed_of_continuous [CompactSpace X] {C : Set (X → ℝ)} (hC : IsTestCone C)
    (h : ∀ g₁ ∈ C, ∀ g₂ ∈ C, Continuous g₁ → Continuous g₂ →
      (fun x => min (g₁ x) (g₂ x)) ∈ C) : MinClosed C := by
  intro g₁ hg₁ g₂ hg₂
  obtain ⟨u, hu, hua, hul⟩ := hC.approx_above g₁ hg₁
  obtain ⟨v, hv, hva, hvl⟩ := hC.approx_above g₂ hg₂
  obtain ⟨B₁, hB₁⟩ := (hC.bddUSC g₁ hg₁).2
  obtain ⟨B₂, hB₂⟩ := (hC.bddUSC g₂ hg₂).2
  refine hC.closed_dec (fun n x => min (u n x) (v n x)) _
    (fun n => h _ (hu n).1 _ (hv n).1 (hu n).2 (hv n).2)
    (fun a b hab x => min_le_min (hua hab x) (hva hab x)) ⟨max B₁ B₂, fun x => ?_⟩
    (fun x => (hul x).min (hvl x))
  have h1 := hB₁ x
  have h2 := hB₂ x
  rw [abs_le] at *
  constructor
  · exact le_min (by linarith [le_max_left B₁ B₂]) (by linarith [le_max_right B₁ B₂])
  · exact (min_le_left _ _).trans (by linarith [le_max_left B₁ B₂])

/-- A probability measure split along a measurable set is a mixture of its two conditionals. -/
lemma isMix_cond {μ : ProbabilityMeasure X} {U : Set X} (hU : MeasurableSet U)
    (h1 : (μ : Measure X) U ≠ 0) (h2 : (μ : Measure X) Uᶜ ≠ 0) :
    ∃ (μ₁ μ₂ : ProbabilityMeasure X), (μ₁ : Measure X) = (μ : Measure X)[|U] ∧
      (μ₂ : Measure X) = (μ : Measure X)[|Uᶜ] ∧
      IsMix ((μ : Measure X).real U) μ₁ μ₂ μ := by
  refine ⟨⟨(μ : Measure X)[|U], cond_isProbabilityMeasure h1⟩,
    ⟨(μ : Measure X)[|Uᶜ], cond_isProbabilityMeasure h2⟩, rfl, rfl, ?_⟩
  unfold IsMix
  have e1 : ENNReal.ofReal ((μ : Measure X).real U) = (μ : Measure X) U := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have e2 : ENNReal.ofReal (1 - (μ : Measure X).real U) = (μ : Measure X) Uᶜ := by
    rw [prob_compl_eq_one_sub hU, ENNReal.ofReal_sub _ measureReal_nonneg, e1,
      ENNReal.ofReal_one]
  simp only [ProbabilityMeasure.coe_mk]
  rw [e1, e2]
  ext A hA
  simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← cond_add_cond_compl_eq hU (μ : Measure X) (t := A), mul_comm, mul_comm ((μ : Measure X) Uᶜ)]

/-- Small-set estimate for `k = min g₁ g₂`. -/
lemma valueFn_min_le_of_small [CompactSpace X] [PseudoMetrizableSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) {g₁ g₂ : X → ℝ} (hg₁ : g₁ ∈ C) (hg₂ : g₂ ∈ C) (hc₁ : Continuous g₁)
    (hc₂ : Continuous g₂) {δ : ℝ} {U : Set X}
    (hsmall : ∀ x ∈ U, ∀ y ∈ U, |g₁ x - g₁ y| < δ ∧ |g₂ x - g₂ y| < δ ∧
      |min (g₁ x) (g₂ x) - min (g₁ y) (g₂ y)| < δ)
    (μ : ProbabilityMeasure X) (hμ : (μ : Measure X) Uᶜ = 0) :
    valueFn C (fun x => min (g₁ x) (g₂ x)) μ ≤
      ∫ x, min (g₁ x) (g₂ x) ∂(μ : Measure X) + 2 * δ := by
  have hUne : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Set.compl_empty] at hμ
    simp at hμ
  obtain ⟨x0, hx0⟩ := hUne
  have hae : ∀ᵐ x ∂(μ : Measure X), x ∈ U := by
    rw [ae_iff]; exact hμ
  have hk : Continuous fun x => min (g₁ x) (g₂ x) := hc₁.min hc₂
  have bound : ∀ g ∈ C, Continuous g → (∀ x ∈ U, |g x - g x0| < δ) →
      (∀ x, min (g₁ x) (g₂ x) ≤ g x) → ∀ ν ∈ orbit C μ,
      ∫ x, min (g₁ x) (g₂ x) ∂(ν : Measure X) ≤ g x0 + δ := by
    intro g hg hgc hgU hkg ν hν
    calc ∫ x, min (g₁ x) (g₂ x) ∂(ν : Measure X) ≤ ∫ x, g x ∂(ν : Measure X) :=
          integral_mono (integrable_of_continuous hk _) (integrable_of_continuous hgc _) hkg
      _ ≤ ∫ x, g x ∂(μ : Measure X) := hν g hg
      _ ≤ ∫ _x, (g x0 + δ) ∂(μ : Measure X) := by
          refine integral_mono_ae (integrable_of_continuous hgc _) (integrable_const _) ?_
          filter_upwards [hae] with x hx
          linarith [(abs_lt.1 (hgU x hx)).2]
      _ = g x0 + δ := by simp
  apply valueFn_le
  intro ν hν
  have h1 := bound g₁ hg₁ hc₁ (fun x hx => (hsmall x hx x0 hx0).1) (fun x => min_le_left _ _) ν hν
  have h2 := bound g₂ hg₂ hc₂ (fun x hx => (hsmall x hx x0 hx0).2.1) (fun x => min_le_right _ _)
    ν hν
  have h3 : min (g₁ x0) (g₂ x0) - δ ≤ ∫ x, min (g₁ x) (g₂ x) ∂(μ : Measure X) := by
    calc min (g₁ x0) (g₂ x0) - δ = ∫ _x, (min (g₁ x0) (g₂ x0) - δ) ∂(μ : Measure X) := by simp
      _ ≤ ∫ x, min (g₁ x) (g₂ x) ∂(μ : Measure X) := by
          refine integral_mono_ae (integrable_const _) (integrable_of_continuous hk _) ?_
          filter_upwards [hae] with x hx
          linarith [(abs_lt.1 (hsmall x hx x0 hx0).2.2).1]
  have h4 : ∫ x, min (g₁ x) (g₂ x) ∂(ν : Measure X) ≤ min (g₁ x0) (g₂ x0) + δ := by
    rw [← min_add_add_right]; exact le_min h1 h2
  linarith

/-- **(b) ⇒ (a), core.** If `V⋆_k` is affine for `k = min g₁ g₂` with continuous `g₁, g₂ ∈ C`,
then `k ∈ C`. -/
theorem min_mem_of_affine [CompactSpace X] [PolishSpace X] [BorelSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) {g₁ g₂ : X → ℝ} (hg₁ : g₁ ∈ C) (hg₂ : g₂ ∈ C) (hc₁ : Continuous g₁)
    (hc₂ : Continuous g₂) (hV : IsMixAffine (valueFn C (fun x => min (g₁ x) (g₂ x)))) :
    (fun x => min (g₁ x) (g₂ x)) ∈ C := by
  classical
  set k : X → ℝ := fun x => min (g₁ x) (g₂ x) with hk_def
  have hk : Continuous k := hc₁.min hc₂
  have hkb : ∃ B, ∀ x, |k x| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_univ.image hk.abs).isBounded.bddAbove
    exact ⟨B, fun x => hB ⟨x, Set.mem_univ _, rfl⟩⟩
  refine mem_of_forall_stochLE hC hk fun μ ν hνμ => (le_valueFn hkb hνμ).trans ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := by positivity
  let U : X → Set X := fun x0 => {x | |g₁ x - g₁ x0| < δ / 2} ∩ {x | |g₂ x - g₂ x0| < δ / 2} ∩
    {x | |k x - k x0| < δ / 2}
  have hUo : ∀ x0, IsOpen (U x0) := fun x0 =>
    ((isOpen_lt (hc₁.sub continuous_const).abs continuous_const).inter
      (isOpen_lt (hc₂.sub continuous_const).abs continuous_const)).inter
      (isOpen_lt (hk.sub continuous_const).abs continuous_const)
  have hUself : ∀ x0, x0 ∈ U x0 := fun x0 => by
    have : 0 < δ / 2 := by positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simpa using this
  have hUsmall : ∀ x0, ∀ x ∈ U x0, ∀ y ∈ U x0, |g₁ x - g₁ y| < δ ∧ |g₂ x - g₂ y| < δ ∧
      |k x - k y| < δ := by
    rintro x0 x ⟨⟨hx1, hx2⟩, hx3⟩ y ⟨⟨hy1, hy2⟩, hy3⟩
    simp only [Set.mem_ofPred_eq] at hx1 hx2 hx3 hy1 hy2 hy3
    simp only [abs_lt] at *
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.2 ⟨x, hUself x⟩)
  have main : ∀ s : Finset X, ∀ μ : ProbabilityMeasure X,
      (μ : Measure X) (⋃ i ∈ s, U i)ᶜ = 0 → valueFn C k μ ≤ ∫ x, k x ∂(μ : Measure X) + 2 * δ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro μ hμ
      simp at hμ
    | insert a s ha ih =>
      intro μ hμ
      rw [Finset.set_biUnion_insert] at hμ
      set W := ⋃ i ∈ s, U i
      have hUm : MeasurableSet (U a) := (hUo a).measurableSet
      by_cases h1 : (μ : Measure X) (U a) = 0
      · apply ih
        refine measure_mono_null ?_ (measure_union_null h1 hμ)
        intro x hx
        by_cases hxa : x ∈ U a
        · exact Or.inl hxa
        · exact Or.inr fun h => h.elim hxa hx
      by_cases h2 : (μ : Measure X) (U a)ᶜ = 0
      · exact valueFn_min_le_of_small hC hg₁ hg₂ hc₁ hc₂ (hUsmall a) μ h2
      obtain ⟨μ₁, μ₂, e1, e2, hmix⟩ := isMix_cond hUm h1 h2
      have ht : (μ : Measure X).real (U a) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨measureReal_nonneg, measureReal_le_one⟩
      rw [hV μ₁ μ₂ μ _ ht hmix, integral_isMix ht hmix (integrable_of_continuous hk _)
        (integrable_of_continuous hk _)]
      have hb1 := valueFn_min_le_of_small hC hg₁ hg₂ hc₁ hc₂ (hUsmall a) μ₁ (by
        rw [e1, cond_apply hUm]; simp)
      have hb2 := ih μ₂ (by
        rw [e2, cond_apply hUm.compl]
        have : (U a)ᶜ ∩ Wᶜ ⊆ (U a ∪ W)ᶜ := fun x hx h => h.elim hx.1 hx.2
        simp [measure_mono_null this hμ])
      have h5 : 0 ≤ 1 - (μ : Measure X).real (U a) := by linarith [ht.2]
      nlinarith [ht.1]
  have := main s μ (by
    have : (⋃ i ∈ s, U i)ᶜ = ∅ := by
      rw [Set.compl_empty_iff]; exact Set.eq_univ_of_univ_subset hs
    rw [this, measure_empty])
  linarith

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- (b) ⇒ (a). -/
theorem minClosed_of_affine [CompactSpace X] [PolishSpace X] [BorelSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) (hV : ∀ f : X → ℝ, IsBddUSC f → IsMixAffine (valueFn C f)) :
    MinClosed C := by
  refine minClosed_of_continuous hC fun g₁ hg₁ g₂ hg₂ hc₁ hc₂ => ?_
  refine min_mem_of_affine hC hg₁ hg₂ hc₁ hc₂ (hV _ ⟨(hc₁.min hc₂).upperSemicontinuous, ?_⟩)
  obtain ⟨B, hB⟩ := (isCompact_univ.image (hc₁.min hc₂).abs).isBounded.bddAbove
  exact ⟨B, fun x => hB ⟨x, Set.mem_univ _, rfl⟩⟩

/-- The orbit is closed. -/
lemma isClosed_orbit [CompactSpace X] [PseudoMetrizableSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) (μ : ProbabilityMeasure X) : IsClosed (orbit C μ) := by
  have : orbit C μ = ⋂ g ∈ {g : C(X, ℝ) | (g : X → ℝ) ∈ C},
      {ν : ProbabilityMeasure X | ∫ x, g x ∂(ν : Measure X) ≤ ∫ x, g x ∂(μ : Measure X)} := by
    ext ν
    simp only [Set.mem_iInter]
    constructor
    · intro h g hg
      exact h g hg
    · intro h
      exact stochLE_of_continuous hC fun g hg hgc => h ⟨g, hgc⟩ hg
  rw [this]
  exact isClosed_biInter fun g _ =>
    isClosed_le (ProbabilityMeasure.continuous_integral_continuousMap g) continuous_const

/-- Existence of a solution for continuous objectives. -/
lemma exists_mem_solSet [CompactSpace X] [PolishSpace X] [BorelSpace X] {C : Set (X → ℝ)}
    (hC : IsTestCone C) {k : X → ℝ} (hk : Continuous k) (μ : ProbabilityMeasure X) :
    ∃ ν, ν ∈ solSet C k μ := by
  obtain ⟨ν, hν, hmax⟩ := (isClosed_orbit hC μ).isCompact.exists_isMaxOn
    ⟨μ, mem_orbit_self C μ⟩
    (ProbabilityMeasure.continuous_integral_continuousMap (⟨k, hk⟩ : C(X, ℝ))).continuousOn
  exact ⟨ν, hν, fun η hη => hmax hη⟩

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

/-- Continuous approximation from above of a bounded upper semicontinuous function on a
pseudometrizable space (Lipschitz regularization `h_n(x) = sup_y (f y - n d(x,y))`). -/
lemma exists_cont_approx_usc {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {f : X → ℝ} (hf : UpperSemicontinuous f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    ∃ h : ℕ → C(X, ℝ), Antitone (fun n => (h n : X → ℝ)) ∧ (∀ n x, f x ≤ h n x) ∧
      (∀ n x, |h n x| ≤ B) ∧ ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (f x)) := by
  letI := pseudoMetrizableSpacePseudoMetric X
  let g : ℕ → X → ℝ := fun n x => ⨆ y, (f y - n * dist x y)
  have hbdd : ∀ (n : ℕ) x, BddAbove (Set.range fun y => f y - n * dist x y) := by
    intro n x
    refine ⟨B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := (abs_le.1 (hB y)).2
    have : 0 ≤ (n : ℝ) * dist x y := by positivity
    linarith
  have hge : ∀ n x, f x ≤ g n x := by
    intro n x
    have := le_ciSup (hbdd n x) x
    simpa using this
  have hle : ∀ n x, g n x ≤ B := by
    intro n x
    haveI : Nonempty X := ⟨x⟩
    refine ciSup_le fun y => ?_
    have := (abs_le.1 (hB y)).2
    have : 0 ≤ (n : ℝ) * dist x y := by positivity
    linarith
  have hlip : ∀ (n : ℕ) x x', g n x ≤ g n x' + n * dist x x' := by
    intro n x x'
    haveI : Nonempty X := ⟨x⟩
    refine ciSup_le fun y => ?_
    have h1 := le_ciSup (hbdd n x') y
    have h2 : dist x' y ≤ dist x x' + dist x y := by
      have := dist_triangle x' x y
      rw [dist_comm x' x] at this; exact this
    have : (n : ℝ) * dist x' y ≤ n * dist x x' + n * dist x y := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    linarith
  have hcont : ∀ n, Continuous (g n) := fun n =>
    (LipschitzWith.of_le_add_mul' (n : ℝ) (hlip n)).continuous
  refine ⟨fun n => ⟨g n, hcont n⟩, ?_, hge, ?_, ?_⟩
  · intro m n hmn x
    haveI : Nonempty X := ⟨x⟩
    refine ciSup_le fun y => ?_
    have h1 := le_ciSup (hbdd m x) y
    have : (m : ℝ) * dist x y ≤ n * dist x y :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn) dist_nonneg
    change f y - n * dist x y ≤ g m x
    linarith
  · intro n x
    show |g n x| ≤ B
    rw [abs_le]
    have := (abs_le.1 (hB x)).1
    exact ⟨by linarith [hge n x], hle n x⟩
  · intro x
    haveI : Nonempty X := ⟨x⟩
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hge n x), fun a ha => ?_⟩
    have hε : f x < (f x + a) / 2 := by linarith
    have hev := hf x _ hε
    obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * B / δ)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine lt_of_le_of_lt (ciSup_le fun y => ?_) (show (f x + a) / 2 < a by linarith)
    by_cases hy : dist y x < δ
    · have := hδf hy
      have : 0 ≤ (n : ℝ) * dist x y := by positivity
      linarith
    · push Not at hy
      have hnN : (N : ℝ) ≤ n := Nat.cast_le.2 hn
      have h1 : 2 * B < N * δ := by rwa [div_lt_iff₀ hδ] at hN
      have h2 : (N : ℝ) * δ ≤ n * dist x y := by
        rw [dist_comm]
        exact mul_le_mul hnN hy hδ.le (Nat.cast_nonneg n)
      have h3 := (abs_le.1 (hB y)).2
      have h4 := (abs_le.1 (hB x)).1
      linarith

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Under min-closure, a bounded function has a least majorant in `D` (with respect to continuous
majorants in `D`). -/
lemma exists_least_majorant [CompactSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    {D : Set (X → ℝ)} (hD : IsTestCone D) (hmin : MinClosed D) {f : X → ℝ} {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) :
    ∃ fb ∈ D, f ≤ fb ∧ ∀ k : C(X, ℝ), (k : X → ℝ) ∈ D → f ≤ k → fb ≤ k := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨fun _ => 0, hD.const_mem 0, fun x => isEmptyElim x, fun k _ _ x => isEmptyElim x⟩
  letI := pseudoMetrizableSpacePseudoMetric X
  haveI : SecondCountableTopology X := inferInstance
  let S : Set C(X, ℝ) := {k | (k : X → ℝ) ∈ D ∧ f ≤ k}
  have hS : (ContinuousMap.const X B) ∈ S :=
    ⟨hD.const_mem B, fun x => (le_abs_self _).trans (hB x)⟩
  haveI : Nonempty S := ⟨⟨_, hS⟩⟩
  obtain ⟨u, hu⟩ := exists_dense_seq S
  let F : ℕ → X → ℝ := fun k => ((u k : C(X, ℝ)) : X → ℝ)
  have hFlow : ∀ k y, f y ≤ F k y := fun k y => (u k).2.2 y
  have hbdd : ∀ y, BddBelow (Set.range fun k => F k y) :=
    fun y => ⟨f y, by rintro _ ⟨k, rfl⟩; exact hFlow k y⟩
  let fb : X → ℝ := fun y => ⨅ k, F k y
  have hlim : ∀ y, Tendsto (fun n => runMin F n y) atTop (𝓝 (fb y)) := by
    intro y
    have hanti : Antitone fun n => runMin F n y := fun a b hab => runMin_antitone F hab y
    have hb : BddBelow (Set.range fun n => runMin F n y) :=
      ⟨f y, by rintro _ ⟨n, rfl⟩; exact le_runMin F y _ (fun k => hFlow k y) n⟩
    have := tendsto_atTop_ciInf hanti hb
    convert this using 2
    apply le_antisymm
    · exact le_ciInf fun n => le_runMin F y _ (fun k => ciInf_le (hbdd y) k) n
    · exact le_ciInf fun k => (ciInf_le hb k).trans (runMin_le F k y)
  have hfb_le_S : ∀ k : S, ∀ y, fb y ≤ (k : C(X, ℝ)) y := by
    intro k y
    have hcl : IsClosed {k' : S | fb y ≤ (k' : C(X, ℝ)) y} :=
      isClosed_le continuous_const
        ((continuous_eval_const y).comp continuous_subtype_val)
    have hsub : Set.range u ⊆ {k' : S | fb y ≤ (k' : C(X, ℝ)) y} := by
      rintro _ ⟨k, rfl⟩
      exact ciInf_le (hbdd y) k
    have := hcl.closure_subset_iff.2 hsub
    rw [hu.closure_range] at this
    exact this (Set.mem_univ k)
  have hfb_mem : fb ∈ D := by
    refine hD.closed_dec (runMin F) fb (runMin_mem hmin fun k => (u k).2.1)
      (runMin_antitone F) ⟨B, fun y => ?_⟩ hlim
    have h1 : fb y ≤ B := hfb_le_S ⟨_, hS⟩ y
    have h2 : f y ≤ fb y := le_ciInf fun k => hFlow k y
    have h3 := (abs_le.1 (hB y)).1
    rw [abs_le]; constructor <;> linarith
  exact ⟨fb, hfb_mem, fun y => le_ciInf fun k => hFlow k y,
    fun k hk hfk y => hfb_le_S ⟨k, hk, hfk⟩ y⟩

/-- **Pointwise duality.** If every continuous `k ∈ D` dominating the continuous `h` satisfies
`c ≤ k x₀`, then some `η ⪯_D δ_{x₀}` has `c ≤ ∫ h dη`. -/
lemma exists_orbit_ge [CompactSpace X] [T2Space X] [PseudoMetrizableSpace X] [BorelSpace X]
    {D : Set (X → ℝ)} (hD : IsTestCone D) (h : C(X, ℝ)) (x0 : X) (c : ℝ)
    (hc : ∀ k : C(X, ℝ), (k : X → ℝ) ∈ D → (∀ y, h y ≤ k y) → c ≤ k x0) :
    ∃ η : ProbabilityMeasure X, StochLE D (η : Measure X) (Measure.dirac x0) ∧
      c ≤ ∫ x, h x ∂(η : Measure X) := by
  let S : C(X, ℝ) → Set ℝ := fun F =>
    {a | ∃ g ∈ D, Continuous g ∧ (∀ y, F y ≤ g y) ∧ g x0 ≤ a}
  have hne : ∀ F, (S F).Nonempty := by
    intro F
    exact ⟨‖F‖, fun _ => ‖F‖, hD.const_mem _, continuous_const,
      fun y => (le_abs_self _).trans (F.norm_coe_le_norm y), le_rfl⟩
  have hlow : ∀ F, ∀ a ∈ S F, F x0 ≤ a := by
    rintro F a ⟨g, -, -, hg, ha⟩
    exact (hg x0).trans ha
  have hbdd : ∀ F, BddBelow (S F) := fun F => ⟨F x0, hlow F⟩
  have hadd : ∀ F G a b, a ∈ S F → b ∈ S G → a + b ∈ S (F + G) := by
    rintro F G a b ⟨g, hg, hgc, hFg, ha⟩ ⟨g', hg', hgc', hGg, hb⟩
    refine ⟨g + g', hD.add_mem g hg g' hg', hgc.add hgc', fun y => ?_, ?_⟩
    · simp only [ContinuousMap.add_apply, Pi.add_apply]
      linarith [hFg y, hGg y]
    · simp only [Pi.add_apply]; linarith
  have hsmul : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S F → c * a ∈ S (c • F) := by
    rintro c hc F a ⟨g, hg, hgc, hFg, ha⟩
    refine ⟨c • g, hD.smul_mem g hg c hc.le, hgc.const_smul c, fun y => ?_, ?_⟩
    · simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hFg y) hc.le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left ha hc.le
  have hsmul' : ∀ c : ℝ, 0 < c → ∀ F a, a ∈ S (c • F) → a / c ∈ S F := by
    rintro c hc F a ⟨g, hg, hgc, hFg, ha⟩
    refine ⟨c⁻¹ • g, hD.smul_mem g hg _ (inv_nonneg.2 hc.le), hgc.const_smul _, fun y => ?_, ?_⟩
    · have h1 := hFg y
      simp only [ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ha (inv_nonneg.2 hc.le)
  obtain ⟨N_hom, N_add⟩ := sInf_sublinear S hne hbdd hadd hsmul hsmul'
  let N : C(X, ℝ) → ℝ := fun F => sInf (S F)
  have h0 : (0 : X → ℝ) ∈ D := hD.const_mem 0
  have N_nonpos : ∀ F : C(X, ℝ), (∀ y, F y ≤ 0) → N F ≤ 0 :=
    fun F hF => csInf_le (hbdd F) ⟨0, h0, continuous_const, hF, le_rfl⟩
  have N_one : N 1 ≤ 1 :=
    csInf_le (hbdd 1) ⟨fun _ => 1, hD.const_mem 1, continuous_const, fun y => by simp, le_rfl⟩
  have N_neg_one : N (-1) ≤ -1 :=
    csInf_le (hbdd (-1)) ⟨fun _ => -1, hD.const_mem (-1), continuous_const,
      fun y => by simp, le_rfl⟩
  have N_zero : 0 ≤ N 0 := le_csInf (hne 0) fun a ha => by simpa using hlow 0 a ha
  have N_zero' : N 0 = 0 := le_antisymm (N_nonpos 0 fun _ => le_rfl) N_zero
  have H : ∀ c : ℝ, c • h = 0 → (RingHom.id ℝ) c • N h = 0 := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · have : h = 0 := (smul_eq_zero.1 hc).resolve_left hc0
      simp [this, N_zero']
  let ℓ : C(X, ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' h (N h) H
  have hℓ : ∀ F : ℓ.domain, ℓ F ≤ N F := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have := LinearPMap.mkSpanSingleton'_apply h (N h) H c hz
    simp only [RingHom.id_apply, smul_eq_mul] at this
    rw [this]
    exact mkSpan_le N N_hom N_add N_zero h c
  obtain ⟨π, hπ, hle, heq⟩ :=
    exists_prob_of_sublinear N N_hom N_add N_nonpos N_one N_neg_one ℓ hℓ
  have hh : ∫ x, h x ∂π = N h := by
    have := heq ⟨h, Submodule.mem_span_singleton_self h⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton'_apply_self h (N h) H _
  refine ⟨⟨π, hπ⟩, ?_, ?_⟩
  · change StochLE D π (Measure.dirac x0)
    haveI := hπ
    refine stochLE_of_continuous hD fun g hg hgc => ?_
    have h1 := hle ⟨g, hgc⟩
    have h2 : N ⟨g, hgc⟩ ≤ g x0 :=
      csInf_le (hbdd _) ⟨g, hg, hgc, fun y => le_rfl, le_rfl⟩
    rw [integral_dirac]
    exact h1.trans h2
  · change c ≤ ∫ x, h x ∂π
    rw [hh]
    refine le_csInf (hne h) ?_
    rintro a ⟨g, hg, hgc, hhg, ha⟩
    exact (hc ⟨g, hgc⟩ hg hhg).trans ha

/-- **H1 core.** Under min-closure, a bounded upper semicontinuous `f` with
`∫ f dη ≤ f x` whenever `η ⪯_D δ_x` belongs to `D`. -/
theorem mem_of_dirac_monotone [CompactSpace X] [PolishSpace X] [BorelSpace X]
    {D : Set (X → ℝ)} (hD : IsTestCone D) (hmin : MinClosed D) {f : X → ℝ} (hf : IsBddUSC f)
    (hmono : ∀ x (η : ProbabilityMeasure X), StochLE D (η : Measure X) (Measure.dirac x) →
      ∫ y, f y ∂(η : Measure X) ≤ f x) : f ∈ D := by
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨fb, hfbD, hffb, hfbmin⟩ := exists_least_majorant hD hmin hB
  obtain ⟨h, hanti, hfh, hhB, hlim⟩ := exists_cont_approx_usc hf.1 B hB
  suffices hfbf : fb = f by rw [← hfbf]; exact hfbD
  funext x0
  refine le_antisymm ?_ (hffb x0)
  let A : ℕ → Set (ProbabilityMeasure X) := fun n =>
    orbit D (diracPM x0) ∩ {η | fb x0 ≤ ∫ x, h n x ∂(η : Measure X)}
  have hAcl : ∀ n, IsClosed (A n) := fun n =>
    (isClosed_orbit hD _).inter (isClosed_le continuous_const
      (ProbabilityMeasure.continuous_integral_continuousMap (h n)))
  have hAne : ∀ n, (A n).Nonempty := by
    intro n
    obtain ⟨η, hη, hηc⟩ := exists_orbit_ge hD (h n) x0 (fb x0) fun k hk hhk =>
      hfbmin k hk (fun y => (hfh n y).trans (hhk y)) x0
    exact ⟨η, hη, hηc⟩
  have hAdec : ∀ n, A (n + 1) ⊆ A n := by
    rintro n η ⟨hη, hηc⟩
    refine ⟨hη, show fb x0 ≤ _ from (show fb x0 ≤ _ from hηc).trans ?_⟩
    exact integral_mono (integrable_of_continuous (h (n + 1)).continuous _)
      (integrable_of_continuous (h n).continuous _) (hanti (Nat.le_succ n))
  obtain ⟨η, hη⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hAdec
    hAne (hAcl 0).isCompact hAcl
  rw [Set.mem_iInter] at hη
  have hlimint : Tendsto (fun n => ∫ x, h n x ∂(η : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(η : Measure X))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (h n).continuous.aestronglyMeasurable) (integrable_const B) (fun n => ?_)
      (Eventually.of_forall hlim)
    exact Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hhB n x
  have h1 : fb x0 ≤ ∫ x, f x ∂(η : Measure X) :=
    ge_of_tendsto' hlimint fun n => (hη n).2
  exact h1.trans (hmono x0 η (hη 0).1)

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

/-- **Lemma 3.** Orbits are closed and compact. -/
theorem lemma_3' {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (μ : ProbabilityMeasure X) :
    IsClosed (orbit C μ) ∧ IsCompact (orbit C μ) :=
  ⟨isClosed_orbit hC μ, (isClosed_orbit hC μ).isCompact⟩

/-- **Lemma 2.** Under min-closure the envelope of a bounded usc function lies in `C`. -/
theorem lemma_2' {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (hmin : MinClosed C) (f : X → ℝ) (hf : IsBddUSC f) :
    envelope C f ∈ C := by
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨fb, hfbC, hffb, hleast⟩ := exists_least_majorant hC hmin hB
  suffices h : envelope C f = fb by rw [h]; exact hfbC
  funext x
  have hbdd : BddBelow ((fun g : X → ℝ => g x) '' {g | g ∈ C ∧ f ≤ g}) :=
    ⟨f x, by rintro _ ⟨g, ⟨-, hg⟩, rfl⟩; exact hg x⟩
  apply le_antisymm
  · exact csInf_le hbdd ⟨fb, ⟨hfbC, hffb⟩, rfl⟩
  · refine le_csInf ⟨_, fb, ⟨hfbC, hffb⟩, rfl⟩ ?_
    rintro _ ⟨g, ⟨hgC, hfg⟩, rfl⟩
    obtain ⟨u, hu, hanti, hlim⟩ := hC.approx_above g hgC
    have hug : ∀ n y, g y ≤ u n y := fun n y =>
      (show Antitone fun n => u n y from fun a b hab => hanti hab y).le_of_tendsto (hlim y) n
    refine ge_of_tendsto (hlim x) (Eventually.of_forall fun n => ?_)
    exact hleast ⟨u n, (hu n).2⟩ (hu n).1 (fun y => (hfg y).trans (hug n y)) x

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology StochOptCoupling

theorem solution {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (C : Set (X → ℝ)) (hC : IsTestCone C)
    (hmin : MinClosed C) (f : X → ℝ) (hf : IsBddUSC f) :
    envelope C f ∈ C :=
  StochOptCoupling.lemma_2' C hC hmin f hf
