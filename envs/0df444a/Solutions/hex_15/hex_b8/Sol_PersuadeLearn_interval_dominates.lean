-- Prove2me | solution 1 for PersuadeLearn.interval_dominates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:12:05.035269+00:00
-- url     : https://prove2.me/submissions/e74974dc-a226-4831-a93c-7a5c682dede8

import Mathlib
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
import Definitions.hex_ee.hex_84.Def_PersuadeLearn_BlackwellPreserving
import Definitions.hex_77.hex_af.Def_PersuadeLearn_Kernels

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-- The clipped Radon–Nikodym density of `ν` with respect to `μ`, with values in `[0, 1]`. -/
noncomputable def clipDens (ν μ : Measure Belief) (x : Belief) : ℝ :=
  min 1 ((ν.rnDeriv μ x).toReal)

lemma measurable_clipDens (ν μ : Measure Belief) : Measurable (clipDens ν μ) :=
  measurable_const.min (Measure.measurable_rnDeriv ν μ).ennreal_toReal

lemma clipDens_mem (ν μ : Measure Belief) (x : Belief) :
    0 ≤ clipDens ν μ x ∧ clipDens ν μ x ≤ 1 :=
  ⟨le_min zero_le_one ENNReal.toReal_nonneg, min_le_left _ _⟩

/-- A sub-measure of a finite measure is that measure with the clipped density. -/
lemma withDensity_clipDens {μ ν : Measure Belief} [IsFiniteMeasure μ] (h : ν ≤ μ) :
    μ.withDensity (fun x => ENNReal.ofReal (clipDens ν μ x)) = ν := by
  have hac : ν ≪ μ := Measure.absolutelyContinuous_of_le h
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_of_le μ h
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq ν μ hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_le_one_of_le h, Measure.rnDeriv_lt_top ν μ] with x hx hxt
  unfold clipDens
  rw [min_eq_right (by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hx
    simpa using this)]
  exact ENNReal.ofReal_toReal hxt.ne

/-- `μ` with a real density `d` (used for `0 ≤ d ≤ 1`). -/
noncomputable def wd (μ : Measure Belief) (d : Belief → ℝ) : Measure Belief :=
  μ.withDensity (fun x => ENNReal.ofReal (d x))

lemma wd_clipDens {μ ν : Measure Belief} [IsFiniteMeasure μ] (h : ν ≤ μ) :
    wd μ (clipDens ν μ) = ν := withDensity_clipDens h

section
variable {μ : Measure Belief} [IsFiniteMeasure μ] {d d' : Belief → ℝ}

lemma wd_le_of_le (hd' : ∀ x, d x ≤ d' x) : wd μ d ≤ wd μ d' :=
  withDensity_mono (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hd' x))

lemma wd_one : wd μ (fun _ => 1) = μ := by
  simp [wd]

lemma wd_le (hd1 : ∀ x, d x ≤ 1) : wd μ d ≤ μ := by
  conv_rhs => rw [← wd_one (μ := μ)]
  exact wd_le_of_le hd1

lemma isFiniteMeasure_wd (hd1 : ∀ x, d x ≤ 1) : IsFiniteMeasure (wd μ d) :=
  isFiniteMeasure_of_le μ (wd_le hd1)

lemma wd_add (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (hd'0 : ∀ x, 0 ≤ d' x) :
    wd μ (fun x => d x + d' x) = wd μ d + wd μ d' := by
  unfold wd
  have : (fun x => ENNReal.ofReal (d x + d' x)) =
      (fun x => ENNReal.ofReal (d x)) + (fun x => ENNReal.ofReal (d' x)) := by
    funext x; simp [ENNReal.ofReal_add (hd0 x) (hd'0 x)]
  rw [this, withDensity_add_left (f := fun x => ENNReal.ofReal (d x)) hd.ennreal_ofReal]

lemma wd_sub (hd : Measurable d) (hd' : Measurable d') (hd0 : ∀ x, 0 ≤ d x)
    (hdd' : ∀ x, d x ≤ d' x) (hd1 : ∀ x, d x ≤ 1) :
    wd μ d' - wd μ d = wd μ (fun x => d' x - d x) := by
  have h : wd μ d' = wd μ (fun x => d' x - d x) + wd μ d := by
    rw [← wd_add (d := fun x => d' x - d x) (hd'.sub hd) (fun x => sub_nonneg.2 (hdd' x)) hd0]
    congr 1; funext x; ring
  have := isFiniteMeasure_wd (μ := μ) hd1
  rw [h, Measure.add_sub_cancel]

/-- Integral against `wd μ d`. -/
lemma integral_wd (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (g : Belief → ℝ) :
    ∫ x, g x ∂(wd μ d) = ∫ x, d x * g x ∂μ := by
  unfold wd
  have : (fun x => ENNReal.ofReal (d x)) = fun x => ((Real.toNNReal (d x) : NNReal) : ENNReal) :=
    rfl
  rw [this, integral_withDensity_eq_integral_smul (f := fun x => Real.toNNReal (d x))
    (measurable_real_toNNReal.comp hd)]
  congr 1
  funext x
  simp [NNReal.smul_def, Real.coe_toNNReal _ (hd0 x)]

lemma mass_wd (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    mass (wd μ d) = ∫ x, d x ∂μ := by
  have := isFiniteMeasure_wd (μ := μ) hd1
  have h := integral_wd (μ := μ) hd hd0 (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at h
  simpa [mass] using h

lemma firstMoment_wd (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) :
    firstMoment (wd μ d) = ∫ x, d x * (x : ℝ) ∂μ :=
  integral_wd hd hd0 _

lemma integrable_dens (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    Integrable d μ :=
  Integrable.of_bound hd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hd0 x)]; exact hd1 x)

lemma integrable_dens_mul (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1) :
    Integrable (fun x : Belief => d x * (x : ℝ)) μ :=
  Integrable.of_bound (hd.mul measurable_subtype_coe).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd0 x), abs_of_nonneg x.2.1]
      exact mul_le_one₀ (hd1 x) x.2.1 x.2.2)

end

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

lemma integrable_coe (X : Measure Belief) [IsFiniteMeasure X] :
    Integrable (fun y : Belief => (y : ℝ)) X :=
  Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)

lemma firstMoment_eq_lintegral (X : Measure Belief) :
    firstMoment X = (∫⁻ x, ENNReal.ofReal (x : ℝ) ∂X).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => x.2.1)
    measurable_subtype_coe.aestronglyMeasurable

lemma firstMoment_nonneg (X : Measure Belief) : 0 ≤ firstMoment X :=
  integral_nonneg fun x => x.2.1

lemma lintegral_ofReal_probKernel {κ : Kernel Belief Belief} (hκ : IsProbKernel κ) (x : Belief) :
    ∫⁻ y, ENNReal.ofReal (y : ℝ) ∂(κ x) = ENNReal.ofReal (x : ℝ) := by
  haveI := hκ.1
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coe _)
    (Filter.Eventually.of_forall fun y => y.2.1), hκ.2 x]

lemma firstMoment_bind (X : Measure Belief) {κ : Kernel Belief Belief} (hκ : IsProbKernel κ) :
    firstMoment (X.bind κ) = firstMoment X := by
  rw [firstMoment_eq_lintegral, firstMoment_eq_lintegral,
    Measure.lintegral_bind κ.aemeasurable (measurable_subtype_coe.ennreal_ofReal.aemeasurable)]
  simp_rw [lintegral_ofReal_probKernel hκ]

lemma bind_apply_univ (X : Measure Belief) (κ : Kernel Belief Belief) [IsMarkovKernel κ] :
    X.bind κ Set.univ = X Set.univ := by
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp

lemma mass_bind (X : Measure Belief) (κ : Kernel Belief Belief) [IsMarkovKernel κ] :
    mass (X.bind κ) = mass X := by
  simp [mass, measureReal_def]

instance isFiniteMeasure_bind (X : Measure Belief) [IsFiniteMeasure X] (κ : Kernel Belief Belief)
    [IsMarkovKernel κ] : IsFiniteMeasure (X.bind κ) :=
  ⟨by rw [bind_apply_univ]; exact measure_lt_top X _⟩

lemma bind_add (X Y : Measure Belief) (κ : Kernel Belief Belief) :
    (X + Y).bind κ = X.bind κ + Y.bind κ :=
  Measure.comp_add (κ := κ)

lemma bind_smul (c : ENNReal) (X : Measure Belief) (κ : Kernel Belief Belief) :
    (c • X).bind κ = c • X.bind κ :=
  Measure.comp_smul (κ := κ) c

lemma bind_mono {X Y : Measure Belief} (h : X ≤ Y) (κ : Kernel Belief Belief) :
    X.bind κ ≤ Y.bind κ := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs κ.aemeasurable]
  exact lintegral_mono' h le_rfl

lemma bind_sub {X Y : Measure Belief} [IsFiniteMeasure X] (h : Y ≤ X) (κ : Kernel Belief Belief)
    [IsMarkovKernel κ] : (X - Y).bind κ = X.bind κ - Y.bind κ := by
  have hY : IsFiniteMeasure Y := isFiniteMeasure_of_le X h
  conv_rhs => rw [← Measure.sub_add_cancel_of_le h, bind_add]
  rw [Measure.add_sub_cancel]

lemma mass_add (X Y : Measure Belief) [IsFiniteMeasure X] [IsFiniteMeasure Y] :
    mass (X + Y) = mass X + mass Y := by
  simp [mass, measureReal_add_apply]

lemma firstMoment_add (X Y : Measure Belief) [IsFiniteMeasure X] [IsFiniteMeasure Y] :
    firstMoment (X + Y) = firstMoment X + firstMoment Y := by
  unfold firstMoment
  rw [integral_add_measure (integrable_coe X) (integrable_coe Y)]

lemma mass_sub {X Y : Measure Belief} [IsFiniteMeasure X] (h : Y ≤ X) :
    mass (X - Y) = mass X - mass Y := by
  have hY : IsFiniteMeasure Y := isFiniteMeasure_of_le X h
  have : mass X = mass (X - Y) + mass Y := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le h]
    exact mass_add _ _
  linarith

lemma firstMoment_sub {X Y : Measure Belief} [IsFiniteMeasure X] (h : Y ≤ X) :
    firstMoment (X - Y) = firstMoment X - firstMoment Y := by
  have hY : IsFiniteMeasure Y := isFiniteMeasure_of_le X h
  have : firstMoment X = firstMoment (X - Y) + firstMoment Y := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le h]
    exact firstMoment_add _ _
  linarith

lemma mass_smul (c : ENNReal) (hc : c ≠ ⊤) (X : Measure Belief) :
    mass (c • X) = c.toReal * mass X := by
  simp [mass, measureReal_def, ENNReal.toReal_mul]

lemma firstMoment_smul (c : ENNReal) (X : Measure Belief) :
    firstMoment (c • X) = c.toReal * firstMoment X := by
  simp [firstMoment, integral_smul_measure]

lemma mass_dirac (x : Belief) : mass (Measure.dirac x) = 1 := by simp [mass]

lemma firstMoment_dirac (x : Belief) : firstMoment (Measure.dirac x) = x := by
  simp [firstMoment]

/-- `(A + X) - (B + Y) = (A - B) + (X - Y)` for sub-measures. -/
lemma add_sub_add {A B X Y : Measure Belief} [IsFiniteMeasure A] [IsFiniteMeasure X]
    (hB : B ≤ A) (hY : Y ≤ X) : (A + X) - (B + Y) = (A - B) + (X - Y) := by
  have hBf : IsFiniteMeasure B := isFiniteMeasure_of_le A hB
  have hYf : IsFiniteMeasure Y := isFiniteMeasure_of_le X hY
  have : A + X = ((A - B) + (X - Y)) + (B + Y) := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le hB, ← Measure.sub_add_cancel_of_le hY]
    rw [add_add_add_comm]
  rw [this, Measure.add_sub_cancel]

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-- The point `0 ∈ [0, 1]`. -/
abbrev b0 : Belief := ⟨0, le_refl 0, zero_le_one⟩

/-- The chain order: the preorder on finite measures generated by
(i) sub-measures `X ≤ Y`, (ii) mean-preserving spreads of a part, `A + X ⪯ A + κ ∘ X`,
(iii) moving mass sitting at `0` to an arbitrary measure of the same mass. -/
inductive ChainLE : Measure Belief → Measure Belief → Prop
  | refl (μ : Measure Belief) : IsFiniteMeasure μ → ChainLE μ μ
  | trans {μ ν ρ : Measure Belief} : ChainLE μ ν → ChainLE ν ρ → ChainLE μ ρ
  | sub {μ ν : Measure Belief} : IsFiniteMeasure ν → μ ≤ ν → ChainLE μ ν
  | mps (A X : Measure Belief) (κ : Kernel Belief Belief) : IsFiniteMeasure A →
      IsFiniteMeasure X → IsProbKernel κ → ChainLE (A + X) (A + X.bind κ)
  | zeroUp (A C : Measure Belief) : IsFiniteMeasure A → IsFiniteMeasure C →
      ChainLE (A + C Set.univ • Measure.dirac b0) (A + C)

lemma ChainLE.finite {μ ν : Measure Belief} (h : ChainLE μ ν) :
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν := by
  induction h with
  | refl μ hμ => exact ⟨hμ, hμ⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | sub hν hle => exact ⟨isFiniteMeasure_of_le _ hle, hν⟩
  | mps A X κ hA hX hκ =>
    haveI := hκ.1
    exact ⟨inferInstance, inferInstance⟩
  | zeroUp A C hA hC =>
    haveI : IsFiniteMeasure (C Set.univ • Measure.dirac b0) :=
      ⟨by simp [measure_lt_top]⟩
    exact ⟨inferInstance, inferInstance⟩

/-! ### Riesz decomposition -/

lemma riesz {A B ν : Measure Belief} [IsFiniteMeasure A] [IsFiniteMeasure B] (h : ν ≤ A + B) :
    ∃ νA νB, νA ≤ A ∧ νB ≤ B ∧ ν = νA + νB := by
  refine ⟨wd A (clipDens ν (A + B)), wd B (clipDens ν (A + B)),
    wd_le fun x => (clipDens_mem _ _ x).2, wd_le fun x => (clipDens_mem _ _ x).2, ?_⟩
  conv_lhs => rw [← wd_clipDens h]
  unfold wd
  rw [withDensity_add_measure]

/-- A sub-measure of `c δ_x` is a multiple of `δ_x`. -/
lemma le_smul_dirac {ν : Measure Belief} {c : ENNReal} {x : Belief}
    (h : ν ≤ c • Measure.dirac x) : ν = ν Set.univ • Measure.dirac x := by
  have h0 : ν {x}ᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    calc ν {x}ᶜ ≤ (c • Measure.dirac x) {x}ᶜ := Measure.le_iff'.1 h _
      _ = 0 := by simp
  have : ν = ν.restrict {x} := (Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; convert h0 using 2; rfl)).symm
  rw [this, Measure.restrict_singleton]
  simp

/-- A probability measure on `[0, 1]` with mean `0` is `δ_0`. -/
lemma probKernel_zero {κ : Kernel Belief Belief} (hκ : IsProbKernel κ) : κ b0 = Measure.dirac b0 := by
  haveI := hκ.1
  have hmean : ∫ y, (y : ℝ) ∂(κ b0) = 0 := hκ.2 b0
  have hae : ∀ᵐ y : Belief ∂(κ b0), (y : ℝ) = 0 := by
    have := (integral_eq_zero_iff_of_nonneg (fun y => y.2.1) (integrable_coe (κ b0))).1 hmean
    filter_upwards [this] with y hy using hy
  have hae' : ∀ᵐ y : Belief ∂(κ b0), y ∈ ({b0} : Set Belief) := by
    filter_upwards [hae] with y hy
    exact Subtype.ext hy
  have : κ b0 = (κ b0).restrict {b0} := (Measure.restrict_eq_self_of_ae_mem hae').symm
  rw [this, Measure.restrict_singleton]
  have h1 : κ b0 {b0} = 1 := by
    rw [← measure_univ (μ := κ b0)]
    refine measure_congr ?_
    filter_upwards [hae'] with y hy
    exact propext (iff_of_true hy trivial)
  rw [h1, one_smul]


lemma fin_smul (C : Measure Belief) [IsFiniteMeasure C] {r : ENNReal} (hr : r ≠ ⊤) :
    IsFiniteMeasure (r • C) :=
  ⟨by simp [ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hr) (measure_lt_top C _)]⟩

lemma smul_sub_smul (C : Measure Belief) [IsFiniteMeasure C] {r s : ENNReal} (hrs : r ≤ s)
    (hs : s ≠ ⊤) : s • C - r • C = (s - r) • C := by
  have hr : r ≠ ⊤ := ne_top_of_le_ne_top hs hrs
  haveI := fin_smul C hr
  have : s • C = (s - r) • C + r • C := by
    rw [← add_smul, tsub_add_cancel_of_le hrs]
  rw [this, Measure.add_sub_cancel]

/-! ### Transport of feasible sub-measures along the chain order -/

theorem chain_transport {a b : Measure Belief} (h : ChainLE a b) :
    ∀ φ : Measure Belief, φ ≤ a → ∃ ψ : Measure Belief, ψ ≤ b ∧ mass ψ = mass φ ∧
      firstMoment φ ≤ firstMoment ψ ∧ ChainLE (a - φ) (b - ψ) := by
  induction h with
  | refl μ hμ =>
    intro φ hφ
    exact ⟨φ, hφ, rfl, le_rfl, ChainLE.refl _ inferInstance⟩
  | trans _ _ ih1 ih2 =>
    intro φ hφ
    obtain ⟨ψ1, h1, hm1, hf1, hc1⟩ := ih1 φ hφ
    obtain ⟨ψ2, h2, hm2, hf2, hc2⟩ := ih2 ψ1 h1
    exact ⟨ψ2, h2, hm2.trans hm1, hf1.trans hf2, hc1.trans hc2⟩
  | @sub μ ν hν hle =>
    intro φ hφ
    refine ⟨φ, hφ.trans hle, rfl, le_rfl, ChainLE.sub inferInstance ?_⟩
    haveI : IsFiniteMeasure φ := isFiniteMeasure_of_le ν (hφ.trans hle)
    refine Measure.sub_le_of_le_add ?_
    rw [Measure.sub_add_cancel_of_le (hφ.trans hle)]
    exact hle
  | mps A X κ hA hX hκ =>
    intro φ hφ
    haveI := hκ.1
    obtain ⟨φA, φX, hφA, hφX, rfl⟩ := riesz hφ
    haveI : IsFiniteMeasure φA := isFiniteMeasure_of_le A hφA
    haveI : IsFiniteMeasure φX := isFiniteMeasure_of_le X hφX
    refine ⟨φA + φX.bind κ, add_le_add hφA (bind_mono hφX κ), ?_, ?_, ?_⟩
    · rw [mass_add, mass_add, mass_bind]
    · rw [firstMoment_add, firstMoment_add, firstMoment_bind _ hκ]
    · rw [add_sub_add hφA hφX, add_sub_add hφA (bind_mono hφX κ), ← bind_sub hφX]
      exact ChainLE.mps _ _ κ inferInstance inferInstance hκ
  | zeroUp A C hA hC =>
    intro φ hφ
    set c := C Set.univ with hc
    have hcT : c ≠ ⊤ := measure_ne_top C _
    haveI := fin_smul (Measure.dirac b0) hcT
    obtain ⟨φA, φ0, hφA, hφ0, rfl⟩ := riesz hφ
    haveI : IsFiniteMeasure φA := isFiniteMeasure_of_le A hφA
    set d := φ0 Set.univ with hd
    have hφ0d : φ0 = d • Measure.dirac b0 := le_smul_dirac hφ0
    have hdc : d ≤ c := by
      have := Measure.le_iff'.1 hφ0 Set.univ
      simpa using this
    set r := d / c with hr
    have hr1 : r ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using hdc)
    have hrT : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
    have hrc : r * c = d := by
      by_cases hc0 : c = 0
      · have : d = 0 := le_antisymm (hc0 ▸ hdc) zero_le
        rw [hc0, this, mul_zero]
      · exact ENNReal.div_mul_cancel hc0 hcT
    haveI := fin_smul C hrT
    haveI : IsFiniteMeasure φ0 := isFiniteMeasure_of_le _ hφ0
    have hrC : r • C ≤ C := by
      refine Measure.le_iff'.2 fun s => ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      calc r * C s ≤ 1 * C s := mul_le_mul_left hr1 _
        _ = C s := one_mul _
    refine ⟨φA + r • C, add_le_add hφA hrC, ?_, ?_, ?_⟩
    · rw [mass_add, mass_add, mass_smul _ hrT, hφ0d, mass_smul _ (ne_top_of_le_ne_top hcT hdc),
        mass_dirac, mul_one]
      congr 1
      simp only [mass, measureReal_def]
      rw [← hc, ← ENNReal.toReal_mul, hrc]
    · rw [firstMoment_add, firstMoment_add, firstMoment_smul, hφ0d, firstMoment_smul,
        firstMoment_dirac]
      simp only [mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg ENNReal.toReal_nonneg (firstMoment_nonneg C))
    · rw [add_sub_add hφA hφ0, add_sub_add hφA hrC]
      have e1 : C - r • C = (1 - r) • C := by
        have := smul_sub_smul C hr1 ENNReal.one_ne_top
        rwa [one_smul] at this
      have e2 : c • Measure.dirac b0 - φ0 = ((1 - r) • C) Set.univ • Measure.dirac b0 := by
        rw [hφ0d, smul_sub_smul _ hdc hcT, Measure.smul_apply, smul_eq_mul, ENNReal.sub_mul
          (fun _ _ => hcT), one_mul, hrc]
      rw [e1, e2]
      exact ChainLE.zeroUp _ _ inferInstance (fin_smul C (by simp))

/-! ### Blackwell order preserving kernels preserve the chain order -/

lemma isProbKernel_id : IsProbKernel (Kernel.id : Kernel Belief Belief) :=
  ⟨inferInstance, fun x => by simp [Kernel.id_apply]⟩

lemma blackwell_scale {σ : Kernel Belief Belief} (hσ : IsProbKernel σ)
    (hB : IsBlackwellPreserving σ) (X : Measure Belief) [IsFiniteMeasure X]
    {κ : Kernel Belief Belief} (hκ : IsProbKernel κ) :
    ∃ κ', IsProbKernel κ' ∧ (X.bind σ).bind κ' = (X.bind κ).bind σ := by
  haveI := hσ.1
  haveI := hκ.1
  by_cases hX : X = 0
  · subst hX
    refine ⟨Kernel.id, isProbKernel_id, ?_⟩
    simp [Measure.bind]
  · set c := X Set.univ
    have hc0 : c ≠ 0 := by simpa [c] using hX
    have hcT : c ≠ ⊤ := measure_ne_top X _
    obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = c⁻¹ • X := ⟨_, rfl⟩
    haveI : IsProbabilityMeasure X₀ := ⟨by
      simp [hX₀, ENNReal.inv_mul_cancel hc0 hcT, c]⟩
    haveI : IsProbabilityMeasure (X₀.bind κ) := ⟨by rw [bind_apply_univ]; exact measure_univ⟩
    obtain ⟨κ', hκ', h'⟩ := hB X₀ (X₀.bind κ) inferInstance inferInstance ⟨κ, hκ, rfl⟩
    refine ⟨κ', hκ', ?_⟩
    have hX' : X = c • X₀ := by
      simp [hX₀, smul_smul, ENNReal.mul_inv_cancel hc0 hcT]
    clear_value c
    subst hX'
    rw [bind_smul, bind_smul, bind_smul, bind_smul, h']

theorem chain_bind {σ : Kernel Belief Belief} (hσ : IsProbKernel σ)
    (hB : IsBlackwellPreserving σ) {a b : Measure Belief} (h : ChainLE a b) :
    ChainLE (a.bind σ) (b.bind σ) := by
  haveI := hσ.1
  induction h with
  | refl μ hμ => exact ChainLE.refl _ inferInstance
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @sub μ ν hν hle => exact ChainLE.sub inferInstance (bind_mono hle σ)
  | mps A X κ hA hX hκ =>
    haveI := hκ.1
    obtain ⟨κ', hκ', h'⟩ := blackwell_scale hσ hB X hκ
    rw [bind_add, bind_add, ← h']
    exact ChainLE.mps _ _ κ' inferInstance inferInstance hκ'
  | zeroUp A C hA hC =>
    rw [bind_add, bind_add, bind_smul, Measure.dirac_bind σ.measurable, probKernel_zero hσ]
    have := ChainLE.zeroUp (A.bind σ) (C.bind σ) inferInstance inferInstance
    rwa [bind_apply_univ] at this

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### Small facts about masses, moments and normalization -/

lemma eq_zero_of_mass_eq_zero {X : Measure Belief} [IsFiniteMeasure X] (h : mass X = 0) :
    X = 0 := by
  have : X Set.univ = 0 := by
    simp only [mass, measureReal_def] at h
    rcases (ENNReal.toReal_eq_zero_iff _).1 h with h | h
    · exact h
    · exact absurd h (measure_ne_top X _)
  exact Measure.measure_univ_eq_zero.1 this

lemma mass_nonneg' (X : Measure Belief) : 0 ≤ mass X := measureReal_nonneg

lemma mass_pos_of_ne_zero {X : Measure Belief} [IsFiniteMeasure X] (h : X ≠ 0) : 0 < mass X := by
  rcases (mass_nonneg' X).lt_or_eq with h' | h'
  · exact h'
  · exact absurd (eq_zero_of_mass_eq_zero h'.symm) h

lemma univ_eq_of_mass_eq {X Y : Measure Belief} [IsFiniteMeasure X] [IsFiniteMeasure Y]
    (h : mass X = mass Y) : X Set.univ = Y Set.univ := by
  simp only [mass, measureReal_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top X _) (measure_ne_top Y _)).1 h

lemma ofReal_mass (X : Measure Belief) [IsFiniteMeasure X] :
    ENNReal.ofReal (mass X) = X Set.univ := by
  simp [mass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top X _)]

lemma fm_le_of_ae_le {X : Measure Belief} [IsFiniteMeasure X] {c : ℝ}
    (h : ∀ᵐ x : Belief ∂X, (x : ℝ) ≤ c) : firstMoment X ≤ c * mass X := by
  unfold firstMoment
  calc ∫ x, (x : ℝ) ∂X ≤ ∫ _x, c ∂X := integral_mono_ae (integrable_coe X) (integrable_const c) h
    _ = c * mass X := by simp [mass, mul_comm]

lemma fm_ge_of_ae_ge {X : Measure Belief} [IsFiniteMeasure X] {c : ℝ}
    (h : ∀ᵐ x : Belief ∂X, c ≤ (x : ℝ)) : c * mass X ≤ firstMoment X := by
  unfold firstMoment
  calc c * mass X = ∫ _x, c ∂X := by simp [mass, mul_comm]
    _ ≤ ∫ x, (x : ℝ) ∂X := integral_mono_ae (integrable_const c) (integrable_coe X) h

/-- If `X` lives on `[a, 1]` and has mean at most `a`, it lives on `{a}`. -/
lemma ae_le_of_fm_le {X : Measure Belief} [IsFiniteMeasure X] {a : ℝ}
    (h : ∀ᵐ x : Belief ∂X, a ≤ (x : ℝ)) (hF : firstMoment X ≤ a * mass X) : ∀ᵐ x : Belief ∂X, (x : ℝ) ≤ a := by
  have hint : Integrable (fun x : Belief => (x : ℝ) - a) X := (integrable_coe X).sub (integrable_const a)
  have h0 : 0 ≤ᵐ[X] fun x : Belief => (x : ℝ) - a := by
    filter_upwards [h] with x hx
    simp only [Pi.zero_apply]; linarith
  have hI : ∫ x, ((x : ℝ) - a) ∂X = 0 := by
    rw [integral_sub (integrable_coe X) (integrable_const a)]
    have : ∫ _x : Belief, a ∂X = a * mass X := by simp [mass, mul_comm]
    rw [this]
    have h1 := fm_ge_of_ae_ge h
    unfold firstMoment at hF h1
    linarith
  have := (integral_eq_zero_iff_of_nonneg_ae h0 hint).1 hI
  filter_upwards [this] with x hx
  simp only [Pi.zero_apply] at hx
  linarith

lemma eq_smul_dirac_of_ae {X : Measure Belief} {x : Belief} (h : ∀ᵐ y ∂X, y = x) :
    X = X Set.univ • Measure.dirac x := by
  have hae : ∀ᵐ y ∂X, y ∈ ({x} : Set Belief) := h
  have h1 : X = X.restrict {x} := (Measure.restrict_eq_self_of_ae_mem hae).symm
  have h2 : X {x} = X Set.univ := by
    refine measure_congr ?_
    filter_upwards [hae] with y hy
    exact propext (iff_of_true hy trivial)
  conv_lhs => rw [h1]
  rw [Measure.restrict_singleton, h2]

/-- Normalization of a finite measure. -/
noncomputable def nrm (Y : Measure Belief) : Measure Belief := (Y Set.univ)⁻¹ • Y

lemma nrm_prob (Y : Measure Belief) [IsFiniteMeasure Y] (hY : Y ≠ 0) :
    IsProbabilityMeasure (nrm Y) := by
  have hc0 : Y Set.univ ≠ 0 := by simpa using hY
  exact ⟨by simp [nrm, ENNReal.inv_mul_cancel hc0 (measure_ne_top Y _)]⟩

lemma fm_nrm (Y : Measure Belief) : firstMoment (nrm Y) = firstMoment Y / mass Y := by
  rw [nrm, firstMoment_smul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

lemma ofReal_mass_smul_nrm (Y : Measure Belief) [IsFiniteMeasure Y] :
    ENNReal.ofReal (mass Y) • nrm Y = Y := by
  rw [ofReal_mass, nrm, smul_smul]
  by_cases hY : Y = 0
  · simp [hY]
  · have hc0 : Y Set.univ ≠ 0 := by simpa using hY
    rw [ENNReal.mul_inv_cancel hc0 (measure_ne_top Y _), one_smul]

lemma ae_of_smul {X : Measure Belief} {c : ENNReal} {p : Belief → Prop} (h : ∀ᵐ x : Belief ∂X, p x) :
    ∀ᵐ x ∂(c • X), p x :=
  Measure.ae_smul_measure h c

/-! ### Combinations of two probability measures and a Dirac mass -/

lemma ofReal_ne_top' (c : ℝ) : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top

lemma fin_comb (P Q : Measure Belief) [IsFiniteMeasure P] [IsFiniteMeasure Q] (c1 c2 c3 : ℝ)
    (x : Belief) : IsFiniteMeasure (ENNReal.ofReal c1 • P + ENNReal.ofReal c2 • Q +
      ENNReal.ofReal c3 • Measure.dirac x) := by
  haveI := fin_smul P (ofReal_ne_top' c1)
  haveI := fin_smul Q (ofReal_ne_top' c2)
  haveI := fin_smul (Measure.dirac x) (ofReal_ne_top' c3)
  infer_instance

lemma univ_comb (P Q : Measure Belief) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {c1 c2 c3 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (x : Belief) :
    (ENNReal.ofReal c1 • P + ENNReal.ofReal c2 • Q + ENNReal.ofReal c3 • Measure.dirac x)
      Set.univ = ENNReal.ofReal (c1 + c2 + c3) := by
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.ofReal_add (by linarith) h3, ENNReal.ofReal_add h1 h2]

lemma fm_comb (P Q : Measure Belief) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {c1 c2 c3 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (x : Belief) :
    firstMoment (ENNReal.ofReal c1 • P + ENNReal.ofReal c2 • Q +
      ENNReal.ofReal c3 • Measure.dirac x) =
      c1 * firstMoment P + c2 * firstMoment Q + c3 * x := by
  haveI := fin_smul P (ofReal_ne_top' c1)
  haveI := fin_smul Q (ofReal_ne_top' c2)
  haveI := fin_smul (Measure.dirac x) (ofReal_ne_top' c3)
  rw [firstMoment_add, firstMoment_add, firstMoment_smul, firstMoment_smul, firstMoment_smul,
    firstMoment_dirac, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2,
    ENNReal.toReal_ofReal h3]

/-! ### The spread kernel -/

/-- The interval `[p, q]` as a subset of `[0, 1]`. -/
def spS (p q : ℝ) : Set Belief := {x | p ≤ (x : ℝ) ∧ (x : ℝ) ≤ q}

lemma measurableSet_spS (p q : ℝ) : MeasurableSet (spS p q) :=
  (measurableSet_le measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)

noncomputable def spW1 (p q : ℝ) : Belief → ℝ :=
  (spS p q).indicator fun x => (q - (x : ℝ)) / (q - p)

noncomputable def spW2 (p q : ℝ) : Belief → ℝ :=
  (spS p q).indicator fun x => ((x : ℝ) - p) / (q - p)

noncomputable def spW3 (p q : ℝ) : Belief → ℝ := (spS p q)ᶜ.indicator fun _ => 1

lemma measurable_spW1 (p q : ℝ) : Measurable (spW1 p q) :=
  ((measurable_const.sub measurable_subtype_coe).div_const _).indicator (measurableSet_spS p q)

lemma measurable_spW2 (p q : ℝ) : Measurable (spW2 p q) :=
  ((measurable_subtype_coe.sub measurable_const).div_const _).indicator (measurableSet_spS p q)

lemma measurable_spW3 (p q : ℝ) : Measurable (spW3 p q) :=
  measurable_const.indicator (measurableSet_spS p q).compl

noncomputable def spreadFun (P Q : Measure Belief) (p q : ℝ) (x : Belief) : Measure Belief :=
  ENNReal.ofReal (spW1 p q x) • P + ENNReal.ofReal (spW2 p q x) • Q +
    ENNReal.ofReal (spW3 p q x) • Measure.dirac x

/-- The spread kernel: a point `x ∈ [p, q]` is split between `P` (mean `p`) and `Q` (mean `q`)
with mean `x`; points outside `[p, q]` stay put. -/
noncomputable def spreadK (P Q : Measure Belief) (p q : ℝ) : Kernel Belief Belief where
  toFun := spreadFun P Q p q
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [spreadFun, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    refine (((measurable_spW1 p q).ennreal_ofReal.mul_const _).add
      ((measurable_spW2 p q).ennreal_ofReal.mul_const _)).add ?_
    exact (measurable_spW3 p q).ennreal_ofReal.mul
      ((Measure.measurable_coe hs).comp Measure.measurable_dirac)

lemma spreadK_apply (P Q : Measure Belief) (p q : ℝ) (x : Belief) :
    spreadK P Q p q x = spreadFun P Q p q x := rfl

lemma spW_in {p q : ℝ} {x : Belief} (hx : x ∈ spS p q) :
    spW1 p q x = (q - x) / (q - p) ∧ spW2 p q x = (x - p) / (q - p) ∧ spW3 p q x = 0 := by
  simp [spW1, spW2, spW3, hx]

lemma spW_out {p q : ℝ} {x : Belief} (hx : x ∉ spS p q) :
    spW1 p q x = 0 ∧ spW2 p q x = 0 ∧ spW3 p q x = 1 := by
  simp [spW1, spW2, spW3, hx]

theorem spreadK_prob (P Q : Measure Belief) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ} (hp : firstMoment P = p) (hq : firstMoment Q = q) (hpq : p < q) :
    IsProbKernel (spreadK P Q p q) := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  have key : ∀ x : Belief, IsProbabilityMeasure (spreadK P Q p q x) ∧
      ∫ y, (y : ℝ) ∂(spreadK P Q p q x) = x := by
    intro x
    rw [spreadK_apply, spreadFun]
    by_cases hx : x ∈ spS p q
    · obtain ⟨e1, e2, e3⟩ := spW_in hx
      have hx' : p ≤ (x : ℝ) ∧ (x : ℝ) ≤ q := hx
      have h1 : 0 ≤ (q - x) / (q - p) := div_nonneg (by linarith) hqp.le
      have h2 : 0 ≤ ((x : ℝ) - p) / (q - p) := div_nonneg (by linarith) hqp.le
      rw [e1, e2, e3]
      refine ⟨⟨?_⟩, ?_⟩
      · rw [univ_comb P Q h1 h2 le_rfl]
        rw [show (q - x) / (q - p) + ((x : ℝ) - p) / (q - p) + 0 = 1 by
          field_simp; ring]
        simp
      · have := fm_comb P Q h1 h2 (le_refl (0 : ℝ)) x
        unfold firstMoment at this hp hq
        rw [this, hp, hq]
        field_simp; ring
    · obtain ⟨e1, e2, e3⟩ := spW_out hx
      rw [e1, e2, e3]
      refine ⟨⟨?_⟩, ?_⟩
      · rw [univ_comb P Q le_rfl le_rfl zero_le_one]; simp
      · have := fm_comb P Q (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) zero_le_one x
        unfold firstMoment at this
        rw [this]; ring
  exact ⟨⟨fun x => (key x).1⟩, fun x => (key x).2⟩

theorem spreadK_bind (P Q : Measure Belief) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {p q : ℝ} (hpq : p < q) (X : Measure Belief) [IsFiniteMeasure X]
    (hX : ∀ᵐ x : Belief ∂X, p ≤ (x : ℝ) ∧ (x : ℝ) ≤ q) :
    X.bind (spreadK P Q p q) =
      ENNReal.ofReal ((q * mass X - firstMoment X) / (q - p)) • P +
      ENNReal.ofReal ((firstMoment X - p * mass X) / (q - p)) • Q := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hXS : ∀ᵐ x : Belief ∂X, x ∈ spS p q := hX
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _)]
  simp only [spreadK_apply, spreadFun, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hcongr : ∀ᵐ x : Belief ∂X, ENNReal.ofReal (spW1 p q x) * P s + ENNReal.ofReal (spW2 p q x) * Q s +
      ENNReal.ofReal (spW3 p q x) * Measure.dirac x s =
      ENNReal.ofReal ((q - x) / (q - p)) * P s + ENNReal.ofReal (((x : ℝ) - p) / (q - p)) * Q s := by
    filter_upwards [hXS] with x hx
    obtain ⟨e1, e2, e3⟩ := spW_in hx
    rw [e1, e2, e3]; simp
  rw [lintegral_congr_ae hcongr]
  have m1 : Measurable fun x : Belief => (q - (x : ℝ)) / (q - p) :=
    (measurable_const.sub measurable_subtype_coe).div_const _
  have m2 : Measurable fun x : Belief => ((x : ℝ) - p) / (q - p) :=
    (measurable_subtype_coe.sub measurable_const).div_const _
  rw [lintegral_add_left (m1.ennreal_ofReal.mul_const _), lintegral_mul_const _ m1.ennreal_ofReal,
    lintegral_mul_const _ m2.ennreal_ofReal]
  have i1 : Integrable (fun x : Belief => (q - (x : ℝ)) / (q - p)) X :=
    ((integrable_const q).sub (integrable_coe X)).div_const _
  have i2 : Integrable (fun x : Belief => ((x : ℝ) - p) / (q - p)) X :=
    ((integrable_coe X).sub (integrable_const p)).div_const _
  have n1 : 0 ≤ᵐ[X] fun x : Belief => (q - (x : ℝ)) / (q - p) := by
    filter_upwards [hX] with x hx
    exact div_nonneg (by linarith [hx.2]) hqp.le
  have n2 : 0 ≤ᵐ[X] fun x : Belief => ((x : ℝ) - p) / (q - p) := by
    filter_upwards [hX] with x hx
    exact div_nonneg (by linarith [hx.1]) hqp.le
  rw [← ofReal_integral_eq_lintegral_ofReal i1 n1, ← ofReal_integral_eq_lintegral_ofReal i2 n2]
  have j1 : ∫ x, (q - (x : ℝ)) / (q - p) ∂X = (q * mass X - firstMoment X) / (q - p) := by
    rw [integral_div, integral_sub (integrable_const q) (integrable_coe X)]
    simp [mass, firstMoment, mul_comm]
  have j2 : ∫ x, ((x : ℝ) - p) / (q - p) ∂X = (firstMoment X - p * mass X) / (q - p) := by
    rw [integral_div, integral_sub (integrable_coe X) (integrable_const p)]
    simp [mass, firstMoment, mul_comm]
  rw [j1, j2]

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-- **Up-lemma.** A measure `X` living below the mean `m` of `Y` (and of the same mass) can be
moved to `Y` in the chain order: spread `X` between `0` and `Y / |Y|`, then move the mass at `0`
up to `Y / |Y|`. -/
theorem chain_up (A X Y : Measure Belief) [IsFiniteMeasure A] [IsFiniteMeasure X]
    [IsFiniteMeasure Y] (hm : mass X = mass Y)
    (hX : ∀ᵐ x : Belief ∂X, (x : ℝ) * mass Y ≤ firstMoment Y) :
    ChainLE (A + X) (A + Y) := by
  by_cases hY0 : Y = 0
  · have hX0 : X = 0 := eq_zero_of_mass_eq_zero (by rw [hm, hY0]; simp [mass])
    rw [hX0, hY0]; exact ChainLE.refl _ inferInstance
  have hmY := mass_pos_of_ne_zero hY0
  haveI := nrm_prob Y hY0
  by_cases hF0 : firstMoment Y = 0
  · have hX0 : ∀ᵐ y : Belief ∂X, y = b0 := by
      filter_upwards [hX] with x hx
      rw [hF0] at hx
      apply Subtype.ext
      show (x : ℝ) = 0
      have := x.2.1
      nlinarith
    rw [eq_smul_dirac_of_ae hX0, univ_eq_of_mass_eq hm]
    exact ChainLE.zeroUp A Y inferInstance inferInstance
  · obtain ⟨m, hmdef⟩ : ∃ m, m = firstMoment Y / mass Y := ⟨_, rfl⟩
    have hm0 : 0 < m := hmdef ▸ div_pos (lt_of_le_of_ne (firstMoment_nonneg Y) (Ne.symm hF0)) hmY
    have hK := spreadK_prob (Measure.dirac b0) (nrm Y) (p := 0) (q := m)
      (by rw [firstMoment_dirac]) (by rw [fm_nrm, hmdef]) hm0
    have hXS : ∀ᵐ x : Belief ∂X, (0 : ℝ) ≤ x ∧ (x : ℝ) ≤ m := by
      filter_upwards [hX] with x hx
      exact ⟨x.2.1, hmdef ▸ (le_div_iff₀ hmY).2 hx⟩
    have hb := spreadK_bind (Measure.dirac b0) (nrm Y) hm0 X hXS
    have step1 := ChainLE.mps A X (spreadK (Measure.dirac b0) (nrm Y) 0 m) inferInstance
      inferInstance hK
    rw [hb] at step1
    obtain ⟨sP, hsPdef⟩ : ∃ s, s = (m * mass X - firstMoment X) / (m - 0) := ⟨_, rfl⟩
    obtain ⟨sQ, hsQdef⟩ : ∃ s, s = (firstMoment X - 0 * mass X) / (m - 0) := ⟨_, rfl⟩
    rw [← hsPdef, ← hsQdef] at step1
    have hFX : firstMoment X ≤ m * mass X :=
      fm_le_of_ae_le (by filter_upwards [hXS] with x hx using hx.2)
    have hsP : 0 ≤ sP := hsPdef ▸ div_nonneg (by linarith) (by linarith)
    have hsQ : 0 ≤ sQ := hsQdef ▸ div_nonneg (by simp [firstMoment_nonneg]) (by linarith)
    have hsum : sP + sQ = mass Y := by
      have := hm0.ne'
      rw [← hm, hsPdef, hsQdef, ← add_div, div_eq_iff (by linarith)]
      ring
    haveI := fin_smul (nrm Y) (ofReal_ne_top' sP)
    haveI := fin_smul (nrm Y) (ofReal_ne_top' sQ)
    haveI := fin_smul (Measure.dirac b0) (ofReal_ne_top' sP)
    have step2 := ChainLE.zeroUp (A + ENNReal.ofReal sQ • nrm Y) (ENNReal.ofReal sP • nrm Y)
      inferInstance inferInstance
    have e1 : (ENNReal.ofReal sP • nrm Y) Set.univ = ENNReal.ofReal sP := by simp
    rw [e1] at step2
    have e2 : A + (ENNReal.ofReal sP • Measure.dirac b0 + ENNReal.ofReal sQ • nrm Y) =
        A + ENNReal.ofReal sQ • nrm Y + ENNReal.ofReal sP • Measure.dirac b0 := by
      rw [add_comm (ENNReal.ofReal sP • Measure.dirac b0), ← add_assoc]
    have e3 : A + ENNReal.ofReal sQ • nrm Y + ENNReal.ofReal sP • nrm Y = A + Y := by
      rw [add_assoc, ← add_smul, ← ENNReal.ofReal_add hsQ hsP, add_comm sQ, hsum,
        ofReal_mass_smul_nrm]
    rw [e2] at step1
    rw [e3] at step2
    exact step1.trans step2

/-- **Spread-up lemma.** If `N` lives on `[a, b]`, `P` lives outside `(a, b)`, they have equal
mass and `N` has the smaller first moment, then `R + N ⪯ R + P` in the chain order. -/
theorem chain_spread_up (R N P : Measure Belief) [IsFiniteMeasure R] [IsFiniteMeasure N]
    [IsFiniteMeasure P] (a b : ℝ) (hN : ∀ᵐ x : Belief ∂N, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b)
    (hP : ∀ᵐ x : Belief ∂P, (x : ℝ) ≤ a ∨ b ≤ (x : ℝ))
    (hm : mass N = mass P) (hF : firstMoment N ≤ firstMoment P) : ChainLE (R + N) (R + P) := by
  obtain ⟨L, hLdef⟩ : ∃ L : Set Belief, L = {x : Belief | (x : ℝ) ≤ a} := ⟨_, rfl⟩
  have hL : MeasurableSet L := hLdef ▸ measurableSet_le measurable_subtype_coe measurable_const
  obtain ⟨PL, hPLdef⟩ : ∃ Q, Q = P.restrict L := ⟨_, rfl⟩
  obtain ⟨PH, hPHdef⟩ : ∃ Q, Q = P.restrict Lᶜ := ⟨_, rfl⟩
  have hPsplit : P = PL + PH := by rw [hPLdef, hPHdef, Measure.restrict_add_restrict_compl hL]
  haveI : IsFiniteMeasure PL := hPLdef ▸ inferInstance
  haveI : IsFiniteMeasure PH := hPHdef ▸ inferInstance
  have hPL : ∀ᵐ x : Belief ∂PL, (x : ℝ) ≤ a := by
    have := ae_restrict_mem (μ := P) hL
    rw [← hPLdef] at this
    filter_upwards [this] with x hx
    rw [hLdef] at hx; exact hx
  have hPH : ∀ᵐ x : Belief ∂PH, a < (x : ℝ) ∧ b ≤ (x : ℝ) := by
    have h1 := ae_restrict_mem (μ := P) hL.compl
    have h2 := ae_restrict_of_ae (s := Lᶜ) hP
    rw [← hPHdef] at h1 h2
    filter_upwards [h1, h2] with x h1 h2
    rw [hLdef] at h1
    have : a < (x : ℝ) := lt_of_not_ge h1
    exact ⟨this, h2.resolve_left (not_le.2 this)⟩
  have hNa : ∀ᵐ x : Belief ∂N, a ≤ (x : ℝ) := hN.mono fun x hx => hx.1
  have hNb : ∀ᵐ x : Belief ∂N, (x : ℝ) ≤ b := hN.mono fun x hx => hx.2
  have hmass : mass P = mass PL + mass PH := by rw [hPsplit, mass_add]
  have hFsplit : firstMoment P = firstMoment PL + firstMoment PH := by
    rw [hPsplit, firstMoment_add]
  have hmPL := mass_nonneg' PL
  have hmPH := mass_nonneg' PH
  have hFNa : a * mass N ≤ firstMoment N := fm_ge_of_ae_ge hNa
  by_cases hH0 : PH = 0
  · have hFP : firstMoment P ≤ a * mass P := by
      rw [hPsplit, hH0, add_zero]; exact fm_le_of_ae_le hPL
    have hNa' := ae_le_of_fm_le hNa (by rw [hm]; linarith)
    refine chain_up R N P hm ?_
    filter_upwards [hNa', hNa] with x h1 h2
    have : (x : ℝ) = a := le_antisymm h1 h2
    rw [this, ← hm]; linarith
  by_cases hL0 : PL = 0
  · have hFP : b * mass P ≤ firstMoment P := by
      rw [hPsplit, hL0, zero_add]; exact fm_ge_of_ae_ge (hPH.mono fun x hx => hx.2)
    refine chain_up R N P hm ?_
    filter_upwards [hNb] with x hx
    nlinarith [mass_nonneg' P]
  have hmL := mass_pos_of_ne_zero hL0
  have hmH := mass_pos_of_ne_zero hH0
  obtain ⟨mL, hmLdef⟩ : ∃ m, m = firstMoment PL / mass PL := ⟨_, rfl⟩
  obtain ⟨mH, hmHdef⟩ : ∃ m, m = firstMoment PH / mass PH := ⟨_, rfl⟩
  have hFPL : firstMoment PL = mL * mass PL := by rw [hmLdef, div_mul_cancel₀ _ hmL.ne']
  have hFPH : firstMoment PH = mH * mass PH := by rw [hmHdef, div_mul_cancel₀ _ hmH.ne']
  have hmLa : mL ≤ a := hmLdef ▸ (div_le_iff₀ hmL).2 (fm_le_of_ae_le hPL)
  have hmHb : b ≤ mH := hmHdef ▸ (le_div_iff₀ hmH).2 (fm_ge_of_ae_ge (hPH.mono fun x hx => hx.2))
  by_cases hlt : mL < mH
  swap
  · refine chain_up R N P hm ?_
    filter_upwards [hNb] with x hx
    push Not at hlt
    rw [hFsplit, hFPL, hFPH, hmass]
    nlinarith
  haveI := nrm_prob PL hL0
  haveI := nrm_prob PH hH0
  have hK := spreadK_prob (nrm PL) (nrm PH) (p := mL) (q := mH) (by rw [fm_nrm, hmLdef])
    (by rw [fm_nrm, hmHdef]) hlt
  have hNS : ∀ᵐ x : Belief ∂N, mL ≤ (x : ℝ) ∧ (x : ℝ) ≤ mH := by
    filter_upwards [hN] with x hx
    exact ⟨hmLa.trans hx.1, hx.2.trans hmHb⟩
  have hb := spreadK_bind (nrm PL) (nrm PH) hlt N hNS
  have step1 := ChainLE.mps R N (spreadK (nrm PL) (nrm PH) mL mH) inferInstance inferInstance hK
  rw [hb] at step1
  obtain ⟨sL, hsLdef⟩ : ∃ s, s = (mH * mass N - firstMoment N) / (mH - mL) := ⟨_, rfl⟩
  obtain ⟨sH, hsHdef⟩ : ∃ s, s = (firstMoment N - mL * mass N) / (mH - mL) := ⟨_, rfl⟩
  rw [← hsLdef, ← hsHdef] at step1
  have hd : 0 < mH - mL := sub_pos.2 hlt
  have hsum : sL + sH = mass N := by rw [hsLdef, hsHdef]; field_simp; ring
  have hsLge : mass PL ≤ sL := by
    rw [hsLdef, le_div_iff₀ hd]
    rw [hm, hmass] at *
    rw [hFsplit, hFPL, hFPH] at hF
    nlinarith
  have hsH0 : 0 ≤ sH := by
    rw [hsHdef]
    refine div_nonneg ?_ hd.le
    have : mL * mass N ≤ a * mass N := mul_le_mul_of_nonneg_right hmLa (mass_nonneg' N)
    linarith
  obtain ⟨e, hedef⟩ : ∃ e, e = sL - mass PL := ⟨_, rfl⟩
  have he : 0 ≤ e := by rw [hedef]; linarith
  have hsHe : sH + e = mass PH := by rw [hedef]; linarith
  haveI := fin_smul (nrm PL) (ofReal_ne_top' e)
  haveI := fin_smul (nrm PH) (ofReal_ne_top' e)
  haveI := fin_smul (nrm PH) (ofReal_ne_top' sH)
  have eL : ENNReal.ofReal sL • nrm PL = PL + ENNReal.ofReal e • nrm PL := by
    have h1 := ofReal_mass_smul_nrm PL
    calc ENNReal.ofReal sL • nrm PL = ENNReal.ofReal (mass PL + e) • nrm PL := by
          rw [hedef]; congr 2; ring
      _ = ENNReal.ofReal (mass PL) • nrm PL + ENNReal.ofReal e • nrm PL := by
          rw [ENNReal.ofReal_add hmPL he, add_smul]
      _ = PL + ENNReal.ofReal e • nrm PL := by rw [h1]
  have e2 : R + (ENNReal.ofReal sL • nrm PL + ENNReal.ofReal sH • nrm PH) =
      (R + PL + ENNReal.ofReal sH • nrm PH) + ENNReal.ofReal e • nrm PL := by
    rw [eL, add_assoc, add_assoc, add_assoc, add_comm (ENNReal.ofReal e • nrm PL)]
  rw [e2] at step1
  have hmE : mass (ENNReal.ofReal e • nrm PL) = mass (ENNReal.ofReal e • nrm PH) := by
    rw [mass_smul _ (ofReal_ne_top' e), mass_smul _ (ofReal_ne_top' e)]
    simp [mass, measure_univ]
  have hab : a ≤ b := by
    have hN0 : N ≠ 0 := by
      intro h0
      have : mass N = 0 := by rw [h0]; simp [mass]
      linarith
    haveI : (ae N).NeBot := ae_neBot.2 hN0
    obtain ⟨x, hx⟩ := hN.exists
    linarith [hx.1, hx.2]
  have step2 := chain_up (R + PL + ENNReal.ofReal sH • nrm PH) (ENNReal.ofReal e • nrm PL)
    (ENNReal.ofReal e • nrm PH) hmE (by
      rw [mass_smul _ (ofReal_ne_top' e), firstMoment_smul, fm_nrm, ← hmHdef]
      have hnr : mass (nrm PH) = 1 := by simp [mass, measure_univ]
      rw [hnr, mul_one]
      have hPL' : ∀ᵐ x : Belief ∂(nrm PL), (x : ℝ) ≤ a := by
        unfold nrm; exact ae_of_smul hPL
      filter_upwards [ae_of_smul (c := ENNReal.ofReal e) hPL'] with x hx
      rw [ENNReal.toReal_ofReal he]
      nlinarith)
  have e3 : R + PL + ENNReal.ofReal sH • nrm PH + ENNReal.ofReal e • nrm PH = R + P := by
    rw [add_assoc, ← add_smul, ← ENNReal.ofReal_add hsH0 he, hsHe, ofReal_mass_smul_nrm,
      add_assoc, ← hPsplit]
  rw [e3] at step2
  exact step1.trans step2

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-! ### The quantile cutoff of a finite measure on `[0, 1]` -/

/-- The set `{x : ℝ | m ≤ μ([0, x])}` whose infimum is the `m`-quantile. -/
def quantSet (μ : Measure Belief) (m : ℝ) : Set ℝ :=
  {x : ℝ | ENNReal.ofReal m ≤ μ {y : Belief | (y : ℝ) ≤ x}}

/-- The cutoff (quantile) of mass `m`: `-1` if `m ≤ 0`, `2` if `m ≥ |μ|`, and otherwise
`inf {x : m ≤ μ([0, x])}`. -/
noncomputable def cutoff (μ : Measure Belief) (m : ℝ) : ℝ :=
  if m ≤ 0 then -1 else if mass μ ≤ m then 2 else sInf (quantSet μ m)

lemma measurableSet_le_real (x : ℝ) : MeasurableSet {y : Belief | (y : ℝ) ≤ x} :=
  measurableSet_le measurable_subtype_coe measurable_const

lemma measurableSet_lt_real (x : ℝ) : MeasurableSet {y : Belief | (y : ℝ) < x} :=
  measurableSet_lt measurable_subtype_coe measurable_const

lemma measurableSet_eq_real (x : ℝ) : MeasurableSet {y : Belief | (y : ℝ) = x} :=
  measurableSet_eq_fun measurable_subtype_coe measurable_const

lemma quantSet_mono_right (μ : Measure Belief) (m : ℝ) {x x' : ℝ} (hx : x ∈ quantSet μ m)
    (hxx' : x ≤ x') : x' ∈ quantSet μ m := by
  simp only [quantSet, Set.mem_ofPred_eq] at hx ⊢
  exact le_trans hx (measure_mono fun y (hy : (y : ℝ) ≤ x) => le_trans hy hxx')

lemma mass_eq (μ : Measure Belief) [IsFiniteMeasure μ] : ENNReal.ofReal (mass μ) = μ Set.univ := by
  simp [mass, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

section cutoff
variable (μ : Measure Belief) [IsFiniteMeasure μ] (m : ℝ)

lemma one_mem_quantSet (hm : m ≤ mass μ) : (1 : ℝ) ∈ quantSet μ m := by
  have : {y : Belief | (y : ℝ) ≤ 1} = Set.univ := Set.eq_univ_of_forall fun y => y.2.2
  simp only [quantSet, Set.mem_ofPred_eq, this, ← mass_eq]
  exact ENNReal.ofReal_le_ofReal hm

lemma quantSet_bddBelow (hm : 0 < m) : BddBelow (quantSet μ m) := by
  refine ⟨0, fun x hx => ?_⟩
  by_contra h
  push Not at h
  have : {y : Belief | (y : ℝ) ≤ x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
    absurd (lt_of_le_of_lt (y.2.1) (lt_of_le_of_lt hy h)) (lt_irrefl _)
  simp only [quantSet, Set.mem_ofPred_eq, this, measure_empty, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hx
  linarith

variable {μ m}

lemma cutoff_mem_Icc (hm0 : 0 < m) (hm1 : m < mass μ) : cutoff μ m ∈ Set.Icc (0 : ℝ) 1 := by
  have hc : cutoff μ m = sInf (quantSet μ m) := by
    simp [cutoff, not_le.2 hm0, not_le.2 hm1]
  rw [hc]
  refine ⟨le_csInf ⟨1, one_mem_quantSet μ m hm1.le⟩ fun x hx => ?_,
    csInf_le (quantSet_bddBelow μ m hm0) (one_mem_quantSet μ m hm1.le)⟩
  by_contra h
  push Not at h
  have : {y : Belief | (y : ℝ) ≤ x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
    absurd (lt_of_le_of_lt (y.2.1) (lt_of_le_of_lt hy h)) (lt_irrefl _)
  simp only [quantSet, Set.mem_ofPred_eq, this, measure_empty, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at hx
  linarith

/-- The cutoff charges at least mass `m` on `[0, c]`. -/
lemma le_measure_le_cutoff (hm0 : 0 < m) (hm1 : m < mass μ) :
    ENNReal.ofReal m ≤ μ {y : Belief | (y : ℝ) ≤ cutoff μ m} := by
  have hc : cutoff μ m = sInf (quantSet μ m) := by
    simp [cutoff, not_le.2 hm0, not_le.2 hm1]
  set c := cutoff μ m
  have hne : (quantSet μ m).Nonempty := ⟨1, one_mem_quantSet μ m hm1.le⟩
  have hbdd := quantSet_bddBelow μ m hm0
  -- every `c + 1/(n+1)` lies in the quantile set
  have hmem : ∀ n : ℕ, c + 1 / ((n : ℝ) + 1) ∈ quantSet μ m := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hx, hxlt⟩ := exists_lt_of_csInf_lt hne (show sInf (quantSet μ m) <
      c + 1 / ((n : ℝ) + 1) by rw [← hc]; linarith)
    exact quantSet_mono_right μ m hx hxlt.le
  have hinter : {y : Belief | (y : ℝ) ≤ c} =
      ⋂ n : ℕ, {y : Belief | (y : ℝ) ≤ c + 1 / ((n : ℝ) + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hy n
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hy
      by_contra h
      push Not at h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
      have := hy n
      linarith
  have hanti : Antitone fun n : ℕ => {y : Belief | (y : ℝ) ≤ c + 1 / ((n : ℝ) + 1)} := by
    intro i j hij y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun n : ℕ => {y : Belief | (y : ℝ) ≤ c + 1 / ((n : ℝ) + 1)})
    (fun n => (measurableSet_le_real (c + 1 / ((n : ℝ) + 1))).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  rw [hinter]
  exact ge_of_tendsto' ht fun n => hmem n

/-- Strictly below the cutoff there is at most mass `m`. -/
lemma measure_lt_cutoff_le (hm0 : 0 < m) (hm1 : m < mass μ) :
    μ {y : Belief | (y : ℝ) < cutoff μ m} ≤ ENNReal.ofReal m := by
  have hc : cutoff μ m = sInf (quantSet μ m) := by
    simp [cutoff, not_le.2 hm0, not_le.2 hm1]
  set c := cutoff μ m
  have hbdd := quantSet_bddBelow μ m hm0
  have hnot : ∀ x, x < c → μ {y : Belief | (y : ℝ) ≤ x} < ENNReal.ofReal m := by
    intro x hx
    by_contra h
    push Not at h
    have : c ≤ x := by rw [hc]; exact csInf_le hbdd h
    linarith
  have hunion : {y : Belief | (y : ℝ) < c} =
      ⋃ n : ℕ, {y : Belief | (y : ℝ) ≤ c - 1 / ((n : ℝ) + 1)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => {y : Belief | (y : ℝ) ≤ c - 1 / ((n : ℝ) + 1)} := by
    intro i j hij y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    linarith
  rw [hunion, hmono.measure_iUnion]
  exact iSup_le fun n => (hnot _ (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)).le

end cutoff

/-! ### The lower part of mass `m` -/

/-- Fraction of the atom at the cutoff that belongs to the lower part. -/
noncomputable def lowFrac (μ : Measure Belief) (m : ℝ) : ℝ :=
  if μ.real {y : Belief | (y : ℝ) = cutoff μ m} = 0 then 0
  else (m - μ.real {y : Belief | (y : ℝ) < cutoff μ m}) /
    μ.real {y : Belief | (y : ℝ) = cutoff μ m}

/-- Density (w.r.t. `μ`) of the lower part of mass `m`: `1` below the cutoff, `lowFrac` at the
cutoff, `0` above. -/
noncomputable def lowDens (μ : Measure Belief) (m : ℝ) (y : Belief) : ℝ :=
  if (y : ℝ) < cutoff μ m then 1 else if (y : ℝ) = cutoff μ m then lowFrac μ m else 0

/-- The lower part of mass `m` of `μ` (the measure with CDF `min(F_μ, m)`). -/
noncomputable def lowPart (μ : Measure Belief) (m : ℝ) : Measure Belief := wd μ (lowDens μ m)

lemma measurable_lowDens (μ : Measure Belief) (m : ℝ) : Measurable (lowDens μ m) := by
  unfold lowDens
  exact Measurable.ite (measurableSet_lt_real _) measurable_const
    (Measurable.ite (measurableSet_eq_real _) measurable_const measurable_const)

section low
variable {μ : Measure Belief} [IsFiniteMeasure μ] {m : ℝ}

lemma cutoff_of_nonpos (hm : m ≤ 0) : cutoff μ m = -1 := by simp [cutoff, hm]

lemma cutoff_of_ge (hm0 : 0 < m) (hm : mass μ ≤ m) : cutoff μ m = 2 := by
  simp [cutoff, not_le.2 hm0, hm]

lemma mass_nonneg (μ : Measure Belief) : 0 ≤ mass μ := measureReal_nonneg

/-- Real-valued cutoff inequalities in the generic case. -/
lemma cutoff_real_bounds (hm0 : 0 < m) (hm1 : m < mass μ) :
    μ.real {y : Belief | (y : ℝ) < cutoff μ m} ≤ m ∧
      m ≤ μ.real {y : Belief | (y : ℝ) < cutoff μ m} +
        μ.real {y : Belief | (y : ℝ) = cutoff μ m} := by
  have h1 := measure_lt_cutoff_le hm0 hm1
  have h2 := le_measure_le_cutoff hm0 hm1
  have hsplit : {y : Belief | (y : ℝ) ≤ cutoff μ m} =
      {y : Belief | (y : ℝ) < cutoff μ m} ∪ {y : Belief | (y : ℝ) = cutoff μ m} := by
    ext y; simp [le_iff_lt_or_eq]
  have hdisj : Disjoint {y : Belief | (y : ℝ) < cutoff μ m} {y : Belief | (y : ℝ) = cutoff μ m} :=
    Set.disjoint_left.2 fun y h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  constructor
  · rw [measureReal_def]
    exact (ENNReal.toReal_le_of_le_ofReal hm0.le h1)
  · rw [hsplit, measure_union hdisj (measurableSet_eq_real _)] at h2
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
      (measure_ne_top _ _)]
    exact (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩)).1 h2

lemma lowFrac_mem (hm0 : 0 < m) (hm1 : m < mass μ) :
    0 ≤ lowFrac μ m ∧ lowFrac μ m ≤ 1 := by
  obtain ⟨h1, h2⟩ := cutoff_real_bounds (μ := μ) hm0 hm1
  unfold lowFrac
  split_ifs with he
  · simp
  · have hpos : 0 < μ.real {y : Belief | (y : ℝ) = cutoff μ m} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm he)
    exact ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩

lemma lowDens_mem (m : ℝ) (y : Belief) : 0 ≤ lowDens μ m y ∧ lowDens μ m y ≤ 1 := by
  unfold lowDens
  split_ifs with h1 h2
  · simp
  · rcases le_or_gt m 0 with hm | hm
    · rw [cutoff_of_nonpos hm] at h2; linarith [y.2.1]
    · rcases le_or_gt (mass μ) m with hm' | hm'
      · rw [cutoff_of_ge hm hm'] at h2; linarith [y.2.2]
      · exact lowFrac_mem hm hm'
  · simp

lemma lowPart_le (m : ℝ) : lowPart μ m ≤ μ := wd_le fun y => (lowDens_mem m y).2

lemma isFiniteMeasure_lowPart (m : ℝ) : IsFiniteMeasure (lowPart μ m) :=
  isFiniteMeasure_of_le μ (lowPart_le m)

lemma lowDens_of_nonpos (hm : m ≤ 0) (y : Belief) : lowDens μ m y = 0 := by
  have h1 : ¬ (y : ℝ) < -1 := by linarith [y.2.1]
  have h2 : ¬ (y : ℝ) = -1 := by linarith [y.2.1]
  simp [lowDens, cutoff_of_nonpos hm, h1, h2]

lemma lowDens_of_ge (hm0 : 0 < m) (hm : mass μ ≤ m) (y : Belief) : lowDens μ m y = 1 := by
  have h1 : (y : ℝ) < 2 := by linarith [y.2.2]
  simp [lowDens, cutoff_of_ge hm0 hm, h1]

lemma integral_lowDens (hm0 : 0 ≤ m) (hm1 : m ≤ mass μ) : ∫ y, lowDens μ m y ∂μ = m := by
  rcases eq_or_lt_of_le hm0 with rfl | hm0
  · simp [lowDens_of_nonpos (le_refl (0 : ℝ))]
  rcases eq_or_lt_of_le hm1 with hm1 | hm1
  · rw [show lowDens μ m = fun _ => 1 from funext (lowDens_of_ge hm0 hm1.ge)]
    simp [hm1, mass]
  obtain ⟨h1, h2⟩ := cutoff_real_bounds (μ := μ) hm0 hm1
  have hd : lowDens μ m = fun y => Set.indicator {y : Belief | (y : ℝ) < cutoff μ m} 1 y +
      lowFrac μ m * Set.indicator {y : Belief | (y : ℝ) = cutoff μ m} 1 y := by
    funext y
    unfold lowDens
    by_cases hy : (y : ℝ) < cutoff μ m
    · have : ¬ (y : ℝ) = cutoff μ m := ne_of_lt hy
      simp [hy, this]
    · by_cases hy' : (y : ℝ) = cutoff μ m
      · simp [hy, hy']
      · simp [hy, hy']
  have i1 : Integrable (fun y => Set.indicator {y : Belief | (y : ℝ) < cutoff μ m}
      (1 : Belief → ℝ) y) μ := (integrable_const (1 : ℝ)).indicator (measurableSet_lt_real _)
  have i2 : Integrable (fun y => lowFrac μ m * Set.indicator {y : Belief | (y : ℝ) = cutoff μ m}
      (1 : Belief → ℝ) y) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_eq_real _)).const_mul _
  rw [hd, integral_add i1 i2, integral_const_mul, integral_indicator_one (measurableSet_lt_real _),
    integral_indicator_one (measurableSet_eq_real _)]
  unfold lowFrac
  split_ifs with he
  · rw [he] at h2; simp; linarith
  · field_simp; ring

lemma mass_lowPart (hm0 : 0 ≤ m) (hm1 : m ≤ mass μ) : mass (lowPart μ m) = m := by
  unfold lowPart
  rw [mass_wd (measurable_lowDens μ m) (fun y => (lowDens_mem m y).1)
    (fun y => (lowDens_mem m y).2), integral_lowDens hm0 hm1]

lemma cutoff_generic (hm0 : 0 < m) (hm1 : m < mass μ) :
    cutoff μ m = sInf (quantSet μ m) := by
  simp [cutoff, not_le.2 hm0, not_le.2 hm1]

lemma cutoff_mono {m m' : ℝ} (hmm' : m ≤ m') : cutoff μ m ≤ cutoff μ m' := by
  rcases le_or_gt m 0 with hm | hm
  · rw [cutoff_of_nonpos hm]
    rcases le_or_gt m' 0 with hm' | hm'
    · rw [cutoff_of_nonpos hm']
    rcases le_or_gt (mass μ) m' with hm'' | hm''
    · rw [cutoff_of_ge hm' hm'']; norm_num
    · linarith [(cutoff_mem_Icc (μ := μ) hm' hm'').1]
  rcases le_or_gt (mass μ) m with hm1 | hm1
  · rw [cutoff_of_ge hm hm1, cutoff_of_ge (lt_of_lt_of_le hm hmm') (le_trans hm1 hmm')]
  have hm' : 0 < m' := lt_of_lt_of_le hm hmm'
  rcases le_or_gt (mass μ) m' with hm'1 | hm'1
  · rw [cutoff_of_ge hm' hm'1]; linarith [(cutoff_mem_Icc (μ := μ) hm hm1).2]
  rw [cutoff_generic hm hm1, cutoff_generic hm' hm'1]
  exact csInf_le_csInf (quantSet_bddBelow μ m hm) ⟨1, one_mem_quantSet μ m' hm'1.le⟩
    fun x hx => le_trans (ENNReal.ofReal_le_ofReal hmm') hx

lemma lowFrac_mono {m m' : ℝ} (hmm' : m ≤ m') (hc : cutoff μ m = cutoff μ m') :
    lowFrac μ m ≤ lowFrac μ m' := by
  unfold lowFrac
  rw [hc]
  split_ifs with he
  · rfl
  · have hpos : 0 < μ.real {y : Belief | (y : ℝ) = cutoff μ m'} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm he)
    exact div_le_div_of_nonneg_right (by linarith) hpos.le

lemma lowDens_mono {m m' : ℝ} (hmm' : m ≤ m') (y : Belief) :
    lowDens μ m y ≤ lowDens μ m' y := by
  have hc := cutoff_mono (μ := μ) hmm'
  rcases eq_or_lt_of_le hc with hc | hc
  · unfold lowDens
    rw [← hc]
    split_ifs
    · rfl
    · exact lowFrac_mono hmm' hc
    · rfl
  · -- strictly larger cutoff
    by_cases hy : (y : ℝ) < cutoff μ m
    · have : (y : ℝ) < cutoff μ m' := lt_trans hy hc
      simp [lowDens, hy, this]
    · by_cases hy' : (y : ℝ) = cutoff μ m
      · have : (y : ℝ) < cutoff μ m' := hy' ▸ hc
        calc lowDens μ m y ≤ 1 := (lowDens_mem m y).2
          _ = lowDens μ m' y := by simp [lowDens, this]
      · have : lowDens μ m y = 0 := by simp [lowDens, hy, hy']
        rw [this]; exact (lowDens_mem m' y).1

lemma lowPart_mono {m m' : ℝ} (hmm' : m ≤ m') : lowPart μ m ≤ lowPart μ m' :=
  wd_le_of_le (lowDens_mono hmm')

/-- Pointwise sign property of the lower part: below the cutoff the density is `1`, above it is
`0`. -/
lemma lowDens_sign (m : ℝ) (g : Belief → ℝ) (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (y : Belief) : (lowDens μ m y - g y) * ((y : ℝ) - cutoff μ m) ≤ 0 := by
  unfold lowDens
  split_ifs with h1 h2
  · exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hg1 y]) (by linarith)
  · rw [h2]; simp
  · push Not at h1
    have : cutoff μ m < (y : ℝ) := lt_of_le_of_ne h1 (Ne.symm h2)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hg0 y]) (by linarith)

/-- Rearrangement: among densities `0 ≤ g ≤ 1` with the same total mass, the lower-part density
minimizes the first moment. -/
lemma lowDens_rearrangement (m : ℝ) (g : Belief → ℝ) (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg1 : ∀ y, g y ≤ 1) (hmass : ∫ y, g y ∂μ = ∫ y, lowDens μ m y ∂μ) :
    ∫ y, lowDens μ m y * (y : ℝ) ∂μ ≤ ∫ y, g y * (y : ℝ) ∂μ := by
  have hl := measurable_lowDens μ m
  have il := integrable_dens_mul (μ := μ) hl (fun y => (lowDens_mem m y).1)
    (fun y => (lowDens_mem m y).2)
  have ig := integrable_dens_mul (μ := μ) hg hg0 hg1
  have il0 := integrable_dens (μ := μ) hl (fun y => (lowDens_mem m y).1)
    (fun y => (lowDens_mem m y).2)
  have ig0 := integrable_dens (μ := μ) hg hg0 hg1
  set c := cutoff μ m
  have key : ∫ y, (lowDens μ m y - g y) * ((y : ℝ) - c) ∂μ ≤ 0 :=
    integral_nonpos fun y => lowDens_sign m g hg0 hg1 y
  have hexp : ∀ y : Belief, (lowDens μ m y - g y) * ((y : ℝ) - c) =
      (lowDens μ m y * (y : ℝ) - g y * (y : ℝ)) - c * (lowDens μ m y - g y) := by
    intro y; ring
  simp_rw [hexp] at key
  have i1 : Integrable (fun y : Belief => lowDens μ m y * (y : ℝ) - g y * (y : ℝ)) μ := il.sub ig
  have i2 : Integrable (fun y : Belief => c * (lowDens μ m y - g y)) μ :=
    (il0.sub ig0).const_mul c
  rw [integral_sub i1 i2, integral_sub il ig, integral_const_mul,
    integral_sub il0 ig0, hmass, sub_self, mul_zero, sub_zero] at key
  linarith

end low

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

section
variable {μ : Measure Belief} [IsFiniteMeasure μ]

/-- `G(m) = ∫ y d(lowPart μ m)`. -/
noncomputable def lowMoment (μ : Measure Belief) (m : ℝ) : ℝ :=
  ∫ y, lowDens μ m y * (y : ℝ) ∂μ

lemma lowMoment_lipschitz {m m' : ℝ} (hm : 0 ≤ m) (hmm' : m ≤ m') (hm' : m' ≤ mass μ) :
    0 ≤ lowMoment μ m' - lowMoment μ m ∧ lowMoment μ m' - lowMoment μ m ≤ m' - m := by
  have h1 := integrable_dens_mul (μ := μ) (measurable_lowDens μ m')
    (fun y => (lowDens_mem m' y).1) (fun y => (lowDens_mem m' y).2)
  have h2 := integrable_dens_mul (μ := μ) (measurable_lowDens μ m)
    (fun y => (lowDens_mem m y).1) (fun y => (lowDens_mem m y).2)
  have h1' := integrable_dens (μ := μ) (measurable_lowDens μ m')
    (fun y => (lowDens_mem m' y).1) (fun y => (lowDens_mem m' y).2)
  have h2' := integrable_dens (μ := μ) (measurable_lowDens μ m)
    (fun y => (lowDens_mem m y).1) (fun y => (lowDens_mem m y).2)
  have e1 := integral_lowDens (μ := μ) (le_trans hm hmm') hm'
  have e2 := integral_lowDens (μ := μ) hm (le_trans hmm' hm')
  unfold lowMoment
  rw [← integral_sub h1 h2]
  constructor
  · refine integral_nonneg fun y => ?_
    have := lowDens_mono (μ := μ) hmm' y
    have := y.2.1
    show 0 ≤ lowDens μ m' y * (y : ℝ) - lowDens μ m y * (y : ℝ)
    nlinarith
  · have : ∫ y, (lowDens μ m' y * (y : ℝ) - lowDens μ m y * (y : ℝ)) ∂μ ≤
        ∫ y, (lowDens μ m' y - lowDens μ m y) ∂μ := by
      refine integral_mono (h1.sub h2) (h1'.sub h2') fun y => ?_
      have := lowDens_mono (μ := μ) hmm' y
      have := y.2.2
      have := y.2.1
      show lowDens μ m' y * (y : ℝ) - lowDens μ m y * (y : ℝ) ≤ lowDens μ m' y - lowDens μ m y
      nlinarith
    rw [integral_sub h1' h2', e1, e2] at this
    exact this

lemma lowMoment_continuousOn : ContinuousOn (lowMoment μ) (Set.Icc 0 (mass μ)) := by
  have hL : LipschitzOnWith 1 (lowMoment μ) (Set.Icc 0 (mass μ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with hxy | hxy
    · have := lowMoment_lipschitz (μ := μ) hx.1 hxy hy.2
      rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact this.2
    · have := lowMoment_lipschitz (μ := μ) hy.1 hxy hx.2
      rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
      exact this.2
  exact hL.continuousOn

lemma lowMoment_zero : lowMoment μ 0 = 0 := by
  simp [lowMoment, lowDens_of_nonpos (μ := μ) (le_refl (0 : ℝ))]

lemma lowMoment_mass (h : 0 < mass μ) : lowMoment μ (mass μ) = firstMoment μ := by
  simp [lowMoment, lowDens_of_ge (μ := μ) h le_rfl, firstMoment]

/-- The slice density between the quantile levels `s` and `s + β`. -/
noncomputable def sliceDens (μ : Measure Belief) (s β : ℝ) (y : Belief) : ℝ :=
  lowDens μ (s + β) y - lowDens μ s y

lemma sliceDens_mem {s β : ℝ} (hβ : 0 ≤ β) (y : Belief) :
    0 ≤ sliceDens μ s β y ∧ sliceDens μ s β y ≤ 1 := by
  unfold sliceDens
  have := lowDens_mono (μ := μ) (show s ≤ s + β by linarith) y
  have := (lowDens_mem (μ := μ) (s + β) y).2
  have := (lowDens_mem (μ := μ) s y).1
  constructor <;> linarith

lemma measurable_sliceDens (μ : Measure Belief) (s β : ℝ) : Measurable (sliceDens μ s β) :=
  (measurable_lowDens μ _).sub (measurable_lowDens μ _)

/-- The slice of `μ` between the quantile levels `s` and `s + β` is an interval-shaped
sub-measure: it equals `μ` strictly between the two cutoffs and vanishes outside them. -/
lemma slice_shape (s β : ℝ) (hβ : 0 ≤ β) :
    (wd μ (sliceDens μ s β)).restrict
        {x : Belief | cutoff μ s < (x : ℝ) ∧ (x : ℝ) < cutoff μ (s + β)} =
      μ.restrict {x : Belief | cutoff μ s < (x : ℝ) ∧ (x : ℝ) < cutoff μ (s + β)} ∧
    wd μ (sliceDens μ s β)
        {x : Belief | (x : ℝ) < cutoff μ s ∨ cutoff μ (s + β) < (x : ℝ)} = 0 := by
  set I := {x : Belief | cutoff μ s < (x : ℝ) ∧ (x : ℝ) < cutoff μ (s + β)}
  set O := {x : Belief | (x : ℝ) < cutoff μ s ∨ cutoff μ (s + β) < (x : ℝ)}
  have hI : MeasurableSet I :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hO : MeasurableSet O :=
    (measurableSet_lt measurable_subtype_coe measurable_const).union
      (measurableSet_lt measurable_const measurable_subtype_coe)
  have hcs := cutoff_mono (μ := μ) (show s ≤ s + β by linarith)
  constructor
  · unfold wd
    rw [restrict_withDensity hI]
    conv_rhs => rw [← withDensity_one (μ := μ.restrict I)]
    refine withDensity_congr_ae ((ae_restrict_iff' hI).2 (Filter.Eventually.of_forall
      fun y hy => ?_))
    obtain ⟨h1, h2⟩ := hy
    have e1 : lowDens μ (s + β) y = 1 := by simp [lowDens, h2]
    have e2 : lowDens μ s y = 0 := by
      have : ¬ (y : ℝ) < cutoff μ s := not_lt.2 h1.le
      have : ¬ (y : ℝ) = cutoff μ s := ne_of_gt h1
      simp [lowDens, *]
    simp [sliceDens, e1, e2]
  · unfold wd
    rw [withDensity_apply _ hO]
    rw [setLIntegral_congr_fun hO (g := fun _ => 0) (fun y hy => ?_), lintegral_zero]
    rcases hy with hy | hy
    · have h1 : (y : ℝ) < cutoff μ (s + β) := lt_of_lt_of_le hy hcs
      simp [sliceDens, lowDens, hy, h1]
    · have h1 : ¬ (y : ℝ) < cutoff μ (s + β) := not_lt.2 hy.le
      have h2 : ¬ (y : ℝ) = cutoff μ (s + β) := ne_of_gt hy
      have h3 : ¬ (y : ℝ) < cutoff μ s := not_lt.2 (le_trans hcs hy.le)
      have h4 : ¬ (y : ℝ) = cutoff μ s := ne_of_gt (lt_of_le_of_lt hcs hy)
      simp [sliceDens, lowDens, h1, h2, h3, h4]

lemma mass_slice {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) (hsβ : s + β ≤ mass μ) :
    mass (wd μ (sliceDens μ s β)) = β := by
  rw [mass_wd (measurable_sliceDens μ s β) (fun y => (sliceDens_mem hβ y).1)
    (fun y => (sliceDens_mem hβ y).2)]
  unfold sliceDens
  have i1 := integrable_dens (μ := μ) (measurable_lowDens μ (s + β))
    (fun y => (lowDens_mem (s + β) y).1) (fun y => (lowDens_mem (s + β) y).2)
  have i2 := integrable_dens (μ := μ) (measurable_lowDens μ s)
    (fun y => (lowDens_mem s y).1) (fun y => (lowDens_mem s y).2)
  rw [integral_sub i1 i2, integral_lowDens (by linarith) hsβ,
    integral_lowDens hs (by linarith)]
  ring

lemma firstMoment_slice {s β : ℝ} (hβ : 0 ≤ β) :
    firstMoment (wd μ (sliceDens μ s β)) = lowMoment μ (s + β) - lowMoment μ s := by
  rw [firstMoment_wd (measurable_sliceDens μ s β) (fun y => (sliceDens_mem hβ y).1)]
  unfold sliceDens lowMoment
  have i1 := integrable_dens_mul (μ := μ) (measurable_lowDens μ (s + β))
    (fun y => (lowDens_mem (s + β) y).1) (fun y => (lowDens_mem (s + β) y).2)
  have i2 := integrable_dens_mul (μ := μ) (measurable_lowDens μ s)
    (fun y => (lowDens_mem s y).1) (fun y => (lowDens_mem s y).2)
  rw [← integral_sub i1 i2]
  congr 1; funext y; ring

lemma isIntervalMeasure_slice (l : ℝ) {s β : ℝ} (hβ : 0 ≤ β)
    (hF : firstMoment (wd μ (sliceDens μ s β)) = l * mass (wd μ (sliceDens μ s β))) :
    IsIntervalMeasure l μ (wd μ (sliceDens μ s β)) :=
  ⟨wd_le fun y => (sliceDens_mem hβ y).2, hF, cutoff μ s, cutoff μ (s + β),
    (slice_shape s β hβ).1, (slice_shape s β hβ).2⟩

/-- Lemma 5 (existence), in the form used in the proof of Theorem 1: if `μ̄ ≤ l` and some
sub-measure `ψ ≤ μ` of mass `β` satisfies `ψ̄ ≥ l`, then there is an interval measure of `μ` of
mass `β` (a quantile slice of `μ`). -/
theorem exists_interval_slice (l : ℝ) (hμ : firstMoment μ ≤ l * mass μ) (ψ : Measure Belief)
    (hψ : ψ ≤ μ) (hψIC : l * mass ψ ≤ firstMoment ψ) :
    ∃ s, 0 ≤ s ∧ s + mass ψ ≤ mass μ ∧
      IsIntervalMeasure l μ (wd μ (sliceDens μ s (mass ψ))) ∧
      mass (wd μ (sliceDens μ s (mass ψ))) = mass ψ := by
  set β := mass ψ with hβdef
  have hβ0 : 0 ≤ β := measureReal_nonneg
  have hfinψ : IsFiniteMeasure ψ := isFiniteMeasure_of_le μ hψ
  have hβμ : β ≤ mass μ := by
    simp only [hβdef, mass, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_iff'.1 hψ Set.univ)
  -- `φ(s) = F(slice) − l β`
  set φ : ℝ → ℝ := fun s => lowMoment μ (s + β) - lowMoment μ s - l * β
  have hφc : ContinuousOn φ (Set.Icc 0 (mass μ - β)) := by
    have h1 : ContinuousOn (fun s => lowMoment μ (s + β)) (Set.Icc 0 (mass μ - β)) :=
      lowMoment_continuousOn.comp (continuous_add_const β).continuousOn
        (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have h2 : ContinuousOn (lowMoment μ) (Set.Icc 0 (mass μ - β)) :=
      lowMoment_continuousOn.mono (fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
    exact (h1.sub h2).sub continuousOn_const
  -- at `s = 0`: the bottom part has mean at most `l`
  have hφ0 : φ 0 ≤ 0 := by
    simp only [φ, zero_add, lowMoment_zero, sub_zero]
    rcases eq_or_lt_of_le (mass_nonneg μ) with hm | hm
    · have : β = 0 := le_antisymm (hm ▸ hβμ) hβ0
      rw [this]; simp [lowMoment_zero]
    set c := β / mass μ
    have hc0 : 0 ≤ c := div_nonneg hβ0 hm.le
    have hc1 : c ≤ 1 := (div_le_one hm).2 hβμ
    have hr := lowDens_rearrangement (μ := μ) β (fun _ => c) measurable_const (fun _ => hc0)
      (fun _ => hc1) (by
        rw [integral_lowDens hβ0 hβμ, integral_const, smul_eq_mul]
        simp only [c, mass] at hm ⊢
        field_simp)
    unfold lowMoment
    rw [integral_const_mul] at hr
    have : c * ∫ y, (y : ℝ) ∂μ ≤ c * (l * mass μ) := mul_le_mul_of_nonneg_left hμ hc0
    have e : c * (l * mass μ) = l * β := by simp only [c]; field_simp
    unfold firstMoment at this
    linarith
  -- at `s = |μ| − β`: the top part has mean at least `l`
  have hφ1 : 0 ≤ φ (mass μ - β) := by
    simp only [φ, sub_add_cancel]
    rcases eq_or_lt_of_le (mass_nonneg μ) with hm | hm
    · have hβz : β = 0 := le_antisymm (hm ▸ hβμ) hβ0
      rw [hβz, ← hm]; simp [lowMoment_zero]
    rw [lowMoment_mass hm]
    have hr := lowDens_rearrangement (μ := μ) (mass μ - β) (fun y => 1 - clipDens ψ μ y)
      (measurable_const.sub (measurable_clipDens ψ μ))
      (fun y => by linarith [(clipDens_mem ψ μ y).2])
      (fun y => by linarith [(clipDens_mem ψ μ y).1]) (by
        have ic := integrable_dens (μ := μ) (measurable_clipDens ψ μ)
          (fun y => (clipDens_mem ψ μ y).1) (fun y => (clipDens_mem ψ μ y).2)
        rw [integral_lowDens (by linarith) (by linarith), integral_sub (integrable_const 1) ic,
          integral_const, smul_eq_mul, mul_one]
        have := mass_wd (μ := μ) (measurable_clipDens ψ μ) (fun y => (clipDens_mem ψ μ y).1)
          (fun y => (clipDens_mem ψ μ y).2)
        rw [wd_clipDens hψ] at this
        rw [← this, hβdef]; simp [mass])
    have hFψ := firstMoment_wd (μ := μ) (measurable_clipDens ψ μ)
      (fun y => (clipDens_mem ψ μ y).1)
    rw [wd_clipDens hψ] at hFψ
    have ic := integrable_dens_mul (μ := μ) (measurable_clipDens ψ μ)
      (fun y => (clipDens_mem ψ μ y).1) (fun y => (clipDens_mem ψ μ y).2)
    have i1 : Integrable (fun y : Belief => (y : ℝ)) μ :=
      Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg y.2.1]; exact y.2.2)
    have : ∫ y, (1 - clipDens ψ μ y) * (y : ℝ) ∂μ = firstMoment μ - firstMoment ψ := by
      rw [hFψ, firstMoment, ← integral_sub i1 ic]
      congr 1; funext y; ring
    unfold lowMoment at *
    rw [this] at hr
    linarith
  obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc (by linarith) hφc ⟨hφ0, hφ1⟩
  have hFs : firstMoment (wd μ (sliceDens μ s β)) = l * mass (wd μ (sliceDens μ s β)) := by
    rw [firstMoment_slice hβ0, mass_slice hs.1 hβ0 (by linarith [hs.2])]
    simp only [φ] at hφs
    linarith
  exact ⟨s, hs.1, by linarith [hs.2], isIntervalMeasure_slice l hβ0 hFs,
    mass_slice hs.1 hβ0 (by linarith [hs.2])⟩

end

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

/-- **Interval comparison.** Removing an interval measure `ν` from `μ` leaves a larger
measure in the chain order than removing any IC sub-measure `ψ` of the same mass. -/
theorem chain_interval_compare (l : ℝ) (μ ψ ν : Measure Belief) [IsFiniteMeasure μ]
    (hψ : ψ ≤ μ) (hψIC : l * mass ψ ≤ firstMoment ψ) (hν : IsIntervalMeasure l μ ν)
    (hm : mass ν = mass ψ) : ChainLE (μ - ψ) (μ - ν) := by
  obtain ⟨hνμ, hνF, a, b, hin, hout⟩ := hν
  haveI : IsFiniteMeasure ψ := isFiniteMeasure_of_le μ hψ
  haveI : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hνμ
  set g := clipDens ψ μ with hg
  set h := clipDens ν μ with hh
  have mg : Measurable g := measurable_clipDens ψ μ
  have mh : Measurable h := measurable_clipDens ν μ
  have g0 : ∀ x, 0 ≤ g x := fun x => (clipDens_mem ψ μ x).1
  have g1 : ∀ x, g x ≤ 1 := fun x => (clipDens_mem ψ μ x).2
  have h0 : ∀ x, 0 ≤ h x := fun x => (clipDens_mem ν μ x).1
  have h1 : ∀ x, h x ≤ 1 := fun x => (clipDens_mem ν μ x).2
  have wg : wd μ g = ψ := wd_clipDens hψ
  have wh : wd μ h = ν := wd_clipDens hνμ
  set M : Belief → ℝ := fun x => max (g x) (h x) with hM
  have mM : Measurable M := mg.max mh
  set R := wd μ (fun x => 1 - M x) with hR
  set N := wd μ (fun x => M x - g x) with hN
  set P := wd μ (fun x => M x - h x) with hP
  have hR0 : ∀ x, 0 ≤ 1 - M x := fun x => by simp [hM, g1 x, h1 x]
  have hR1 : ∀ x, 1 - M x ≤ 1 := fun x => by
    have := le_max_left (g x) (h x); simp only [hM]; linarith [g0 x]
  have hN0 : ∀ x, 0 ≤ M x - g x := fun x => by simp [hM]
  have hN1 : ∀ x, M x - g x ≤ 1 := fun x => by
    simp only [hM]; linarith [max_le (g1 x) (h1 x), g0 x]
  have hP0 : ∀ x, 0 ≤ M x - h x := fun x => by simp [hM]
  have hP1 : ∀ x, M x - h x ≤ 1 := fun x => by
    simp only [hM]; linarith [max_le (g1 x) (h1 x), h0 x]
  haveI : IsFiniteMeasure R := isFiniteMeasure_wd hR1
  haveI : IsFiniteMeasure N := isFiniteMeasure_wd hN1
  haveI : IsFiniteMeasure P := isFiniteMeasure_wd hP1
  have mR : Measurable fun x => 1 - M x := measurable_const.sub mM
  have mN : Measurable fun x => M x - g x := mM.sub mg
  have mP : Measurable fun x => M x - h x := mM.sub mh
  -- `μ - ψ = R + N`, `μ - ν = R + P`
  have e1 : μ - ψ = R + N := by
    have := wd_sub (μ := μ) mg measurable_const g0 g1 g1
    rw [wd_one, wg] at this
    rw [this, hR, hN, ← wd_add mR hR0 hN0]
    congr 1; funext x; ring
  have e2 : μ - ν = R + P := by
    have := wd_sub (μ := μ) mh measurable_const h0 h1 h1
    rw [wd_one, wh] at this
    rw [this, hR, hP, ← wd_add mR hR0 hP0]
    congr 1; funext x; ring
  -- `N + ψ = P + ν`
  have e3 : N + ψ = P + ν := by
    rw [← wg, ← wh, hN, hP, ← wd_add mN hN0 g0, ← wd_add mP hP0 h0]
    congr 1; funext x; ring
  have hmass : mass N = mass P := by
    have := congrArg mass e3
    rw [mass_add, mass_add] at this
    linarith
  have hF : firstMoment N ≤ firstMoment P := by
    have := congrArg firstMoment e3
    rw [firstMoment_add, firstMoment_add] at this
    rw [hνF, hm] at this
    linarith
  -- supports
  have hNle : N ≤ ν := by
    rw [← wh, hN]; refine wd_le_of_le fun x => ?_
    simp only [hM]; linarith [max_le_add_of_nonneg (g0 x) (h0 x)]
  have hPle : P ≤ μ - ν := by
    rw [e2]; exact Measure.le_add_left le_rfl
  have hNsupp : ∀ᵐ x : Belief ∂N, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b := by
    rw [ae_iff]
    refine le_antisymm ?_ zero_le
    calc N {x | ¬(a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b)} ≤ ν {x | ¬(a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b)} :=
          Measure.le_iff'.1 hNle _
      _ = ν {x : Belief | (x : ℝ) < a ∨ b < (x : ℝ)} := by
          congr 1; ext x; simp only [Set.mem_setOf_eq, not_and_or, not_le]
      _ = 0 := hout
  have hIoo : MeasurableSet {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hPsupp : ∀ᵐ x : Belief ∂P, (x : ℝ) ≤ a ∨ b ≤ (x : ℝ) := by
    rw [ae_iff]
    refine le_antisymm ?_ zero_le
    have hset : {x : Belief | ¬((x : ℝ) ≤ a ∨ b ≤ (x : ℝ))} =
        {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} := by
      ext x; simp only [Set.mem_setOf_eq, not_or, not_le]
    rw [hset]
    calc P {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b}
        ≤ (μ - ν) {x : Belief | a < (x : ℝ) ∧ (x : ℝ) < b} := Measure.le_iff'.1 hPle _
      _ = 0 := by
          rw [Measure.sub_apply hIoo hνμ]
          have hνS := congrArg (fun m : Measure Belief => m Set.univ) hin
          simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hνS
          rw [hνS, tsub_self]
  rw [e1, e2]
  exact chain_spread_up R N P a b hNsupp hPsupp hmass hF

/-- **One step of the domination argument** (measure level). -/
theorem dom_step (l : ℝ) (μ' ν' μ : Measure Belief) [IsFiniteMeasure μ]
    (hc : ChainLE μ' μ) (hν' : ν' ≤ μ') (hIC : IsIC l ν') (hμ : firstMoment μ ≤ l * mass μ) :
    ∃ ν, IsIntervalMeasure l μ ν ∧ mass ν = mass ν' ∧ ChainLE (μ' - ν') (μ - ν) := by
  obtain ⟨ψ, hψ, hmψ, hFψ, hcψ⟩ := chain_transport hc ν' hν'
  have hψIC : l * mass ψ ≤ firstMoment ψ := by
    rw [hmψ]; exact le_trans hIC hFψ
  obtain ⟨s, -, -, hI, hmI⟩ := exists_interval_slice l hμ ψ hψ hψIC
  refine ⟨_, hI, hmI.trans hmψ, hcψ.trans ?_⟩
  exact chain_interval_compare l μ ψ _ hψ hψIC hI hmI

end PersuadeLearn


open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

set_option linter.unusedSectionVars false

open Classical in
/-- The interval measure chosen at one step (if one with the required properties exists). -/
noncomputable def domNu (l : ℝ) (μ' ν' μ : Measure Belief) : Measure Belief :=
  if H : ∃ ν, IsIntervalMeasure l μ ν ∧ mass ν = mass ν' ∧ ChainLE (μ' - ν') (μ - ν) then
    H.choose else 0

lemma domNu_spec {l : ℝ} {μ' ν' μ : Measure Belief}
    (H : ∃ ν, IsIntervalMeasure l μ ν ∧ mass ν = mass ν' ∧ ChainLE (μ' - ν') (μ - ν)) :
    IsIntervalMeasure l μ (domNu l μ' ν' μ) ∧ mass (domNu l μ' ν' μ) = mass ν' ∧
      ChainLE (μ' - ν') (μ - domNu l μ' ν' μ) := by
  classical
  rw [domNu, dif_pos H]; exact H.choose_spec

/-- The continuation measures of the dominating interval sequence. -/
noncomputable def domMu (l : ℝ) (σ : ℕ → Kernel Belief Belief) (μ₁ : Measure Belief)
    (μ' ν' : ℕ → Measure Belief) : ℕ → Measure Belief
  | 0 => μ₁
  | 1 => μ₁
  | (t + 2) => (domMu l σ μ₁ μ' ν' (t + 1) -
      domNu l (μ' (t + 1)) (ν' (t + 1)) (domMu l σ μ₁ μ' ν' (t + 1))).bind (σ (t + 1))

lemma domMu_succ (l : ℝ) (σ : ℕ → Kernel Belief Belief) (μ₁ : Measure Belief)
    (μ' ν' : ℕ → Measure Belief) (t : ℕ) (ht : 1 ≤ t) :
    domMu l σ μ₁ μ' ν' (t + 1) = (domMu l σ μ₁ μ' ν' t -
      domNu l (μ' t) (ν' t) (domMu l σ μ₁ μ' ν' t)).bind (σ t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

lemma lawX_succ (μ₁ : Measure Belief) (σ : ℕ → Kernel Belief Belief) (t : ℕ) (ht : 1 ≤ t) :
    lawX μ₁ σ (t + 1) = (lawX μ₁ σ t).bind (σ t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

lemma isProb_lawX (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁] (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] : ∀ t, IsProbabilityMeasure (lawX μ₁ σ t)
  | 0 => by rw [lawX]; infer_instance
  | 1 => by rw [lawX]; infer_instance
  | (t + 2) => by
    haveI := isProb_lawX μ₁ σ (t + 1)
    rw [lawX]
    exact ⟨by rw [bind_apply_univ]; exact measure_univ⟩

lemma bind_congr_ae {X L : Measure Belief} (hXL : X ≤ L) {κ κ' : Kernel Belief Belief}
    (h : ∀ᵐ x ∂L, κ' x = κ x) : X.bind κ' = X.bind κ := by
  ext s hs
  rw [Measure.bind_apply hs κ'.aemeasurable, Measure.bind_apply hs κ.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_mono hXL h] with x hx
  rw [hx]

lemma natCast_le_of_succ {T : ℕ∞} {t : ℕ} (h : ((t + 1 : ℕ) : ℕ∞) ≤ T) : (t : ℕ∞) ≤ T :=
  le_trans (by exact_mod_cast Nat.le_succ t) h

lemma feas_le_lawX {l : ℝ} {μ₁ : Measure Belief} {σ : ℕ → Kernel Belief Belief}
    [∀ t, IsMarkovKernel (σ t)] {T : ℕ∞} {μ' ν' : ℕ → Measure Belief}
    (h : IsFeasibleSeq l μ₁ σ T μ' ν') :
    ∀ t : ℕ, 1 ≤ t → (t : ℕ∞) ≤ T → μ' t ≤ lawX μ₁ σ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; rw [h.1]; exact le_rfl
  | succ t ht ih =>
    intro hT
    rw [h.2.2 t ht hT, lawX_succ μ₁ σ t ht]
    exact (bind_mono Measure.sub_le _).trans (bind_mono (ih (natCast_le_of_succ hT)) _)

section
variable (l : ℝ) (μ₁ : Measure Belief) [IsProbabilityMeasure μ₁] (σ : ℕ → Kernel Belief Belief)
  [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (μ' ν' : ℕ → Measure Belief)

theorem dom_inv (hπ : firstMoment μ₁ < l) (hσ : IsMartingaleKernels T σ)
    (hBOP : IsBlackwellPreservingMartingale μ₁ σ T) (h : IsFeasibleSeq l μ₁ σ T μ' ν') :
    ∀ t : ℕ, 1 ≤ t → (t : ℕ∞) ≤ T →
      ChainLE (μ' t) (domMu l σ μ₁ μ' ν' t) ∧ domMu l σ μ₁ μ' ν' t ≤ lawX μ₁ σ t ∧
      firstMoment (domMu l σ μ₁ μ' ν' t) ≤ l * mass (domMu l σ μ₁ μ' ν' t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    refine ⟨?_, le_rfl, ?_⟩
    · rw [h.1]; exact ChainLE.refl _ inferInstance
    · show firstMoment μ₁ ≤ l * mass μ₁
      have : mass μ₁ = 1 := by simp [mass]
      rw [this, mul_one]; exact hπ.le
  | succ t ht ih =>
    intro hT
    obtain ⟨ihc, ihle, ihF⟩ := ih (natCast_le_of_succ hT)
    haveI := isProb_lawX μ₁ σ t
    set μt := domMu l σ μ₁ μ' ν' t with hμt
    haveI : IsFiniteMeasure μt := isFiniteMeasure_of_le _ ihle
    obtain ⟨hν'le, hν'IC⟩ := h.2.1 t ⟨ht, natCast_le_of_succ hT⟩
    have H := dom_step l (μ' t) (ν' t) μt ihc hν'le hν'IC ihF
    obtain ⟨hI, hmI, hcI⟩ := domNu_spec H
    set νt := domNu l (μ' t) (ν' t) μt with hνt
    obtain ⟨σ', hσ', hB, hae⟩ := hBOP t ht hT
    have hcb := chain_bind hσ' hB hcI
    rw [bind_congr_ae (Measure.sub_le.trans (feas_le_lawX h t ht (natCast_le_of_succ hT))) hae,
      bind_congr_ae (Measure.sub_le.trans ihle) hae, ← h.2.2 t ht hT] at hcb
    rw [domMu_succ l σ μ₁ μ' ν' t ht, ← hμt, ← hνt]
    have hνμ : νt ≤ μt := hI.1
    haveI : IsFiniteMeasure νt := isFiniteMeasure_of_le _ hνμ
    have hσt : IsProbKernel (σ t) := ⟨inferInstance, hσ t ht hT⟩
    refine ⟨hcb, ?_, ?_⟩
    · rw [lawX_succ μ₁ σ t ht]
      exact bind_mono (Measure.sub_le.trans ihle) _
    · rw [firstMoment_bind _ hσt, mass_bind, firstMoment_sub hνμ, mass_sub hνμ, hI.2.1, mul_sub]
      linarith

theorem interval_dominates_proof (hπ : firstMoment μ₁ < l) (hσ : IsMartingaleKernels T σ)
    (hBOP : IsBlackwellPreservingMartingale μ₁ σ T) (h : IsFeasibleSeq l μ₁ σ T μ' ν') :
    ∃ μ ν : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ ν ∧ IsIntervalSeq l T μ ν ∧
      ∀ t, InHorizon T t → mass (ν t) = mass (ν' t) := by
  have spec : ∀ t, InHorizon T t →
      IsIntervalMeasure l (domMu l σ μ₁ μ' ν' t)
        (domNu l (μ' t) (ν' t) (domMu l σ μ₁ μ' ν' t)) ∧
      mass (domNu l (μ' t) (ν' t) (domMu l σ μ₁ μ' ν' t)) = mass (ν' t) := by
    intro t ht
    obtain ⟨ihc, ihle, ihF⟩ := dom_inv l μ₁ σ T μ' ν' hπ hσ hBOP h t ht.1 ht.2
    haveI := isProb_lawX μ₁ σ t
    haveI : IsFiniteMeasure (domMu l σ μ₁ μ' ν' t) := isFiniteMeasure_of_le _ ihle
    obtain ⟨hν'le, hν'IC⟩ := h.2.1 t ht
    have H := dom_step l (μ' t) (ν' t) _ ihc hν'le hν'IC ihF
    exact ⟨(domNu_spec H).1, (domNu_spec H).2.1⟩
  refine ⟨domMu l σ μ₁ μ' ν', fun t => domNu l (μ' t) (ν' t) (domMu l σ μ₁ μ' ν' t),
    ⟨rfl, fun t ht => ⟨(spec t ht).1.1, le_of_eq (spec t ht).1.2.1.symm⟩,
      fun t ht _ => domMu_succ l σ μ₁ μ' ν' t ht⟩,
    fun t ht => (spec t ht).1, fun t ht => (spec t ht).2⟩

end

end PersuadeLearn


open MeasureTheory ProbabilityTheory

open PersuadeLearn in
theorem solution (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (μ₁ : Measure Belief)
    [IsProbabilityMeasure μ₁] (hπ : firstMoment μ₁ < l) (σ : ℕ → Kernel Belief Belief)
    [∀ t, IsMarkovKernel (σ t)] (T : ℕ∞) (hσ : IsMartingaleKernels T σ)
    (hBOP : IsBlackwellPreservingMartingale μ₁ σ T) (μ' ν' : ℕ → Measure Belief)
    (h : IsFeasibleSeq l μ₁ σ T μ' ν') :
    ∃ μ ν : ℕ → Measure Belief, IsFeasibleSeq l μ₁ σ T μ ν ∧ IsIntervalSeq l T μ ν ∧
      ∀ t, InHorizon T t → mass (ν t) = mass (ν' t) :=
  interval_dominates_proof l μ₁ σ T μ' ν' hπ hσ hBOP h
