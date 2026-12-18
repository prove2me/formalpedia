-- Prove2me | solution 1 for StochOptCoupling.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:41:54.185096+00:00
-- url     : https://prove2.me/submissions/b0eb80a3-cb12-4a35-8934-38565e731a2d

import Mathlib
import Definitions.hex_a4.hex_b8.Def_StochOptCoupling_Primitives
import Definitions.hex_eb.hex_bc.Def_StochOptCoupling_TestCone
import Definitions.hex_68.hex_62.Def_StochOptCoupling_StochOpt
import Definitions.hex_3b.hex_bf.Def_StochOptCoupling_BlackwellPairs
import Theorems.hex_58.hex_8c.Thm_StochOptCoupling_theorem_1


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

section Sec4
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The negated cone `[-C] = {h : -h ∈ C}`. -/
def negCone (C : Set (X → ℝ)) : Set (X → ℝ) := {h | -h ∈ C}

lemma neg_mem_negCone {C : Set (X → ℝ)} {g : X → ℝ} (hg : g ∈ C) : -g ∈ negCone C := by
  simpa [negCone] using hg

lemma IsRegularCone.isTestCone_negCone {C : Set (X → ℝ)} (hC : IsRegularCone C) :
    IsTestCone (negCone C) where
  bddUSC h hh := by
    obtain ⟨hl, B, hB⟩ := hC.bddLSC _ hh
    refine ⟨?_, B, fun x => by simpa using hB x⟩
    have := hl.neg
    simpa using this
  add_mem g hg h hh := by
    show -(g + h) ∈ C
    rw [neg_add]; exact hC.add_mem _ hg _ hh
  smul_mem g hg c hc := by
    show -(c • g) ∈ C
    rw [← smul_neg]; exact hC.smul_mem _ hg c hc
  closed_cont u g hu hlim := by
    show -g ∈ C
    refine hC.closed_cont (fun n => -u n) (-g) (fun n => ⟨(hu n).1, (hu n).2.neg⟩) ?_
    rw [Metric.tendstoUniformly_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with n hn x
    simpa [Real.dist_eq, abs_sub_comm, neg_sub_neg] using hn x
  const_mem c := by
    show -(fun _ => c) ∈ C
    have e : -(fun _ : X => c) = fun _ => -c := by ext; simp
    rw [e]; exact hC.const_mem (-c)
  approx_above g hg := by
    obtain ⟨u, hu, hmono, hlim⟩ := hC.approx_below (-g) hg
    refine ⟨fun n => -u n, fun n => ⟨by simpa [negCone] using (hu n).1, (hu n).2.neg⟩,
      fun a b hab x => by simpa using hmono hab x, fun x => ?_⟩
    simpa using (hlim x).neg
  closed_dec u g hu hanti hB hlim := by
    show -g ∈ C
    obtain ⟨B, hB⟩ := hB
    refine hC.closed_inc (fun n => -u n) (-g) hu (fun a b hab x => by simpa using hanti hab x)
      ⟨B, fun x => by simpa using hB x⟩ fun x => by simpa using (hlim x).neg

lemma maxClosed_iff_minClosed_negCone (C : Set (X → ℝ)) :
    MaxClosed C ↔ MinClosed (negCone C) := by
  constructor
  · intro h g₁ hg₁ g₂ hg₂
    have := h _ hg₁ _ hg₂
    show -(fun x => min (g₁ x) (g₂ x)) ∈ C
    convert this using 1
    ext x; simp [max_neg_neg]
  · intro h g₁ hg₁ g₂ hg₂
    have := h (-g₁) (neg_mem_negCone hg₁) (-g₂) (neg_mem_negCone hg₂)
    simp only [negCone, Set.mem_ofPred_eq] at this
    convert this using 1
    ext x; simp [min_neg_neg]

lemma valueLE_iff_stochLE {C : Set (X → ℝ)} (μ ν : ProbabilityMeasure X) :
    ValueLE C μ ν ↔ StochLE (negCone C) (ν : Measure X) (μ : Measure X) := by
  constructor
  · intro h g hg
    have := h _ hg
    simp only [Pi.neg_apply, integral_neg] at this
    linarith
  · intro h g hg
    have := h (-g) (by simpa [negCone] using hg)
    simp only [Pi.neg_apply, integral_neg] at this
    linarith

lemma IsRegularCone.measurable_of_mem [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) {g : X → ℝ} (hg : g ∈ C) : Measurable g :=
  (hC.bddLSC g hg).1.measurable

lemma IsRegularCone.integrable_of_mem [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) {g : X → ℝ} (hg : g ∈ C) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable g μ := by
  obtain ⟨-, B, hB⟩ := hC.bddLSC g hg
  exact Integrable.of_bound (hC.measurable_of_mem hg).aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)

/-- `δ_x ⪯_C η` in integral form. -/
lemma stochLE_negCone_dirac_iff [OpensMeasurableSpace X] {C : Set (X → ℝ)}
    (hC : IsRegularCone C) (η : Measure X) (x : X) :
    StochLE (negCone C) η (Measure.dirac x) ↔ ∀ g ∈ C, g x ≤ ∫ y, g y ∂η := by
  constructor
  · intro h g hg
    have := h (-g) (neg_mem_negCone hg)
    simp only [Pi.neg_apply, integral_neg] at this
    rw [integral_dirac' _ _ (hC.measurable_of_mem hg).stronglyMeasurable] at this
    linarith
  · intro h g hg
    have hm : Measurable g := by simpa using (hC.measurable_of_mem hg).neg
    have := h _ hg
    simp only [Pi.neg_apply, integral_neg] at this
    rw [integral_dirac' _ _ hm.stronglyMeasurable]
    linarith

lemma dirac_comp (P : Kernel X X) (x : X) : P ∘ₘ Measure.dirac x = P x :=
  Measure.dirac_bind P.measurable x

/-- The kernel equal to `η` at `x` and to the identity elsewhere. -/
noncomputable def kernelAt [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    Kernel X X := by
  classical
  exact Kernel.piecewise (measurableSet_singleton x) (Kernel.const X (η : Measure X))
    (Kernel.deterministic id measurable_id)

instance [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    IsMarkovKernel (kernelAt x η) := by
  unfold kernelAt; infer_instance

lemma kernelAt_apply_self [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) :
    kernelAt x η x = (η : Measure X) := by
  classical
  unfold kernelAt
  rw [Kernel.piecewise_apply]
  simp

lemma kernelAt_apply_ne [MeasurableSingletonClass X] (x : X) (η : ProbabilityMeasure X) {y : X}
    (hy : y ≠ x) : kernelAt x η y = Measure.dirac y := by
  classical
  unfold kernelAt
  rw [Kernel.piecewise_apply]
  simp [hy, Kernel.deterministic_apply]

end Sec4

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

section Sec4b
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

lemma mem_Psi_iff [OpensMeasurableSpace X] {C : Set (X → ℝ)} (hC : IsRegularCone C)
    (P : Kernel X X) :
    P ∈ Psi C ↔ IsMarkovKernel P ∧ ∀ x, StochLE (negCone C) (P x) (Measure.dirac x) := by
  simp only [Psi, Set.mem_ofPred_eq, stochLE_negCone_dirac_iff hC]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun x g hg => h2 g hg x⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun g hg x => h2 x g hg⟩

/-- Information improvement by `Ψ(C)` implies value improvement. -/
lemma valueLE_of_mem_Psi [OpensMeasurableSpace X] [PseudoMetrizableSpace X]
    {C : Set (X → ℝ)} (hC : IsRegularCone C) {P : Kernel X X} (hP : P ∈ Psi C)
    {μ ν : ProbabilityMeasure X} (hν : (ν : Measure X) = P ∘ₘ (μ : Measure X)) :
    ValueLE C μ ν := by
  obtain ⟨hPm, hPx⟩ := (mem_Psi_iff hC P).1 hP
  rw [valueLE_iff_stochLE, hν]
  exact stochLE_comp hC.isTestCone_negCone (μ : Measure X) P (ae_of_all _ hPx)

lemma valueLE_of_infoLE_Psi [OpensMeasurableSpace X] [PseudoMetrizableSpace X]
    {C : Set (X → ℝ)} (hC : IsRegularCone C) {μ ν : ProbabilityMeasure X}
    (h : InfoLE (Psi C) μ ν) : ValueLE C μ ν := by
  obtain ⟨P, hP, hν⟩ := h
  exact valueLE_of_mem_Psi hC hP hν

variable [CompactSpace X] [PolishSpace X] [BorelSpace X]

/-- Sections of `Ψ(C)`. -/
lemma mem_kernelSection_Psi_iff {C : Set (X → ℝ)} (hC : IsRegularCone C) (x : X)
    (η : ProbabilityMeasure X) :
    (η : Measure X) ∈ kernelSection (Psi C) x ↔
      ∀ g ∈ C, Continuous g → g x ≤ ∫ y, g y ∂(η : Measure X) := by
  constructor
  · rintro ⟨P, hP, hPx⟩ g hg _
    rw [← hPx]
    exact hP.2 g hg x
  · intro h
    have hle : StochLE (negCone C) (η : Measure X) (Measure.dirac x) := by
      refine stochLE_of_continuous hC.isTestCone_negCone fun g hg hgc => ?_
      have := h (-g) hg hgc.neg
      simp only [Pi.neg_apply, integral_neg] at this
      rw [integral_dirac' _ _ hgc.measurable.stronglyMeasurable]
      linarith
    refine ⟨kernelAt x η, (mem_Psi_iff hC _).2 ⟨inferInstance, fun y => ?_⟩,
      kernelAt_apply_self x η⟩
    by_cases hy : y = x
    · subst hy; rw [kernelAt_apply_self]; exact hle
    · rw [kernelAt_apply_ne x η hy]; exact fun _ _ => le_rfl

lemma IsRegularCone.isRegularKernelSet_Psi {C : Set (X → ℝ)} (hC : IsRegularCone C) :
    IsRegularKernelSet (Psi C) where
  markov P hP := hP.1
  closedGraph := by
    unfold HasClosedGraph
    have : {q : X × ProbabilityMeasure X | (q.2 : Measure X) ∈ kernelSection (Psi C) q.1} =
        ⋂ g ∈ {g : C(X, ℝ) | (g : X → ℝ) ∈ C},
          {q : X × ProbabilityMeasure X | g q.1 ≤ ∫ y, g y ∂(q.2 : Measure X)} := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_kernelSection_Psi_iff hC]
      constructor
      · intro h g hg; exact h g hg g.continuous
      · intro h g hg hgc; exact h ⟨g, hgc⟩ hg
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_le (g.continuous.comp continuous_fst)
      ((ProbabilityMeasure.continuous_integral_continuousMap g).comp continuous_snd)
  id_mem := by
    refine ⟨inferInstance, fun g hg x => ?_⟩
    rw [Kernel.id_apply, integral_dirac' _ _ (hC.measurable_of_mem hg).stronglyMeasurable]
  convex := by
    intro P hP Q hQ t ht R hR
    have hPm := hP.1
    have hQm := hQ.1
    have hRm : IsMarkovKernel R := ⟨fun x => ⟨by
      rw [hR x]
      simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
        smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add ht.1 (by linarith [ht.2])]
      simp⟩⟩
    refine ⟨hRm, fun g hg x => ?_⟩
    have hi : ∀ (m : Measure X) [IsFiniteMeasure m], Integrable g m :=
      fun m _ => hC.integrable_of_mem hg m
    rw [hR x, integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
      ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (by linarith [ht.2])]
    have h1 := hP.2 g hg x
    have h2 := hQ.2 g hg x
    simp only [smul_eq_mul]
    have h3 : 0 ≤ 1 - t := by linarith [ht.2]
    nlinarith [ht.1]
  rect := by
    intro P hP hsec
    refine ⟨hP, fun g hg x => ?_⟩
    obtain ⟨Q, hQ, hQx⟩ := hsec x
    rw [← hQx]
    exact hQ.2 g hg x

end Sec4b

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace

set_option linter.unusedSectionVars false

namespace StochOptCoupling

/-- **Theorem 2.** -/
theorem theorem_2' {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsBlackwellConsistent R ↔
      ∃ C : Set (X → ℝ), IsRegularCone C ∧ MaxClosed C ∧ ∀ μ ν, (R μ ν ↔ ValueLE C μ ν) := by
  constructor
  · rintro ⟨C, Ps, ⟨hCreg, hPsreg⟩, hCR, hRP⟩
    refine ⟨C, hCreg, ?_, fun μ ν => (hCR μ ν).symm⟩
    have hT := theorem_1 (negCone C) hCreg.isTestCone_negCone
    rw [maxClosed_iff_minClosed_negCone]
    refine (hT.out 0 2).2 ?_
    intro μ ν hνμ
    have hv : ValueLE C μ ν := (valueLE_iff_stochLE μ ν).2 hνμ
    obtain ⟨P, hP, hνeq⟩ := (hRP μ ν).1 ((hCR μ ν).1 hv)
    have hPm := hPsreg.markov P hP
    refine ⟨P, hPm, hνeq, fun x => ?_⟩
    have hinfo : InfoLE Ps (diracPM x) ⟨P x, inferInstance⟩ :=
      ⟨P, hP, (dirac_comp P x).symm⟩
    exact (valueLE_iff_stochLE _ _).1 ((hCR _ _).2 ((hRP _ _).2 hinfo))
  · rintro ⟨C, hCreg, hmax, hRC⟩
    refine ⟨C, Psi C, ⟨hCreg, hCreg.isRegularKernelSet_Psi⟩, fun μ ν => (hRC μ ν).symm,
      fun μ ν => ?_⟩
    constructor
    · intro hR
      have hv := (hRC μ ν).1 hR
      have hT := theorem_1 (negCone C) hCreg.isTestCone_negCone
      have hcoup := (hT.out 0 2).1 ((maxClosed_iff_minClosed_negCone C).1 hmax)
      obtain ⟨P, hPm, hνeq, hP⟩ := hcoup μ ν ((valueLE_iff_stochLE μ ν).1 hv)
      exact ⟨P, (mem_Psi_iff hCreg P).2 ⟨hPm, hP⟩, hνeq⟩
    · intro h
      exact (hRC μ ν).2 (valueLE_of_infoLE_Psi hCreg h)

end StochOptCoupling


open MeasureTheory ProbabilityTheory Filter Topology StochOptCoupling

theorem solution {X : Type*} [TopologicalSpace X] [CompactSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (R : ProbabilityMeasure X → ProbabilityMeasure X → Prop) :
    IsBlackwellConsistent R ↔
      ∃ C : Set (X → ℝ), IsRegularCone C ∧ MaxClosed C ∧ ∀ μ ν, (R μ ν ↔ ValueLE C μ ν) :=
  StochOptCoupling.theorem_2' R
