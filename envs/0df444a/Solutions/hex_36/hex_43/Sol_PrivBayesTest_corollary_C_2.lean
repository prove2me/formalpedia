-- Prove2me | solution 1 for PrivBayesTest.corollary_C_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:15:43.252149+00:00
-- url     : https://prove2.me/submissions/f75e78bb-3770-40e4-94c3-c072b9617017

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_68.hex_dc.Def_PrivBayesTest_klTvValue
import Definitions.hex_8c.hex_80.Def_PrivBayesTest_dualObj
import Definitions.hex_4f.hex_1e.Def_PrivBayesTest_clipLLR
import Theorems.hex_01.hex_48.Thm_PrivBayesTest_proposition_2_3

section
set_option autoImplicit false

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace PrivBayesTest.Dev.Dual

open FoundationsRL.DECLower

variable {X : Type*} [MeasurableSpace X]

/-! ### bounded functions -/

lemma integrable_bdd (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f) (M : ℝ)
    (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hM x)

lemma integrable_exp_bdd (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ x, |f x| ≤ M) : Integrable (fun x => Real.exp (f x)) μ := by
  refine integrable_bdd μ _ (Real.measurable_exp.comp hf) (Real.exp M) fun x => ?_
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact (le_abs_self _).trans (hM x)

/-! ### Gibbs inequality -/

lemma gibbs (R P : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure P]
    (g : X → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) (h : klDiv R P ≠ ⊤) :
    klDiv R (P.tilted g) ≠ ⊤ ∧
    (klDiv R P).toReal = (klDiv R (P.tilted g)).toReal + (∫ x, g x ∂(R))
      - Real.log (∫ x, Real.exp (g x) ∂P) := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp h
  have hexp := integrable_exp_bdd P g hg M hM
  have hgR := integrable_bdd R g hg M hM
  have : IsProbabilityMeasure (P.tilted g) := isProbabilityMeasure_tilted hexp
  have hac' : R ≪ P.tilted g := hac.trans (absolutelyContinuous_tilted hexp)
  have hint' := integrable_llr_tilted_right hac hgR hint hexp
  refine ⟨klDiv_ne_top hac' hint', ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), toReal_klDiv_of_measure_eq hac' (by simp),
    integral_llr_tilted_right hac hgR hexp hint]
  ring

lemma klDiv_tilted_ne_top (P : Measure X) [IsProbabilityMeasure P]
    (g : X → ℝ) (hg : Measurable g) (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    klDiv (P.tilted g) P ≠ ⊤ := by
  have hexp := integrable_exp_bdd P g hg M hM
  have : IsProbabilityMeasure (P.tilted g) := isProbabilityMeasure_tilted hexp
  have h0 : Integrable (llr P P) P := by
    rw [integrable_congr (llr_self P)]; exact integrable_zero _ _ _
  have hgP := integrable_bdd P g hg M hM
  refine klDiv_ne_top (tilted_absolutelyContinuous P g) ?_
  have h1 := integrable_llr_tilted_left (μ := P) (ν := P) (f := g)
    Measure.AbsolutelyContinuous.rfl hgP h0 hexp hg.aemeasurable
  rw [integrable_tilted_iff]
  · have hb : ∀ᵐ x ∂P, llr (P.tilted g) P x
        = g x - Real.log (∫ z, Real.exp (g z) ∂P) := by
      filter_upwards [llr_tilted_left (μ := P) (ν := P) (f := g)
        Measure.AbsolutelyContinuous.rfl hexp hg.aemeasurable, llr_self P] with x hx h2
      rw [hx, h2]; simp
    have : Integrable (fun x => Real.exp (g x) • (g x - Real.log (∫ z, Real.exp (g z) ∂P))) P := by
      refine integrable_bdd P _ ((Real.measurable_exp.comp hg).smul (hg.sub_const _))
        (Real.exp M * (M + |Real.log (∫ z, Real.exp (g z) ∂P)|)) fun x => ?_
      rw [smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (hM x))) ?_ (abs_nonneg _)
        (Real.exp_pos _).le
      exact (abs_sub _ _).trans (by linarith [hM x])
    refine this.congr ?_
    filter_upwards [hb] with x hx
    rw [hx]
  · exact hexp

/-! ### total variation through densities -/

noncomputable def dens (R μ : Measure X) (x : X) : ℝ := (R.rnDeriv μ x).toReal

lemma measurable_dens (R μ : Measure X) : Measurable (dens R μ) :=
  (Measure.measurable_rnDeriv R μ).ennreal_toReal

lemma integrable_dens (R μ : Measure X) [IsFiniteMeasure R] : Integrable (dens R μ) μ :=
  Measure.integrable_toReal_rnDeriv

lemma integral_dens_mul (R μ : Measure X) [IsFiniteMeasure R] [SigmaFinite μ] (h : R ≪ μ)
    (ψ : X → ℝ) : ∫ x, dens R μ x * ψ x ∂μ = ∫ x, ψ x ∂(R) := by
  have := integral_rnDeriv_smul (μ := R) (ν := μ) h (f := ψ)
  simpa [dens, smul_eq_mul] using this

lemma bdd_tv (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    BddAbove (Set.range fun s : {s : Set X // MeasurableSet s} =>
      |(R s.1).toReal - (S s.1).toReal|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨s, rfl⟩
  have h1 : (R s.1).toReal ≤ 1 := measureReal_le_one
  have h2 : (S s.1).toReal ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ (R s.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (S s.1).toReal := ENNReal.toReal_nonneg
  simp only
  rw [abs_le]; constructor <;> linarith

lemma le_tv (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S] (s : Set X)
    (hs : MeasurableSet s) : |(R s).toReal - (S s).toReal| ≤ tvDist R S :=
  le_ciSup (bdd_tv R S) ⟨s, hs⟩

lemma tv_nonneg (R S : Measure X) : 0 ≤ tvDist R S :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma eq_of_tv_zero (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (h : tvDist R S = 0) : R = S := by
  ext s hs
  have := le_tv R S s hs
  rw [h] at this
  have h2 := abs_nonpos_iff.1 this
  rw [sub_eq_zero] at h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h2

lemma two_tv (R S μ : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S] [SigmaFinite μ]
    (hR : R ≪ μ) (hS : S ≪ μ) :
    2 * tvDist R S = ∫ x, |dens R μ x - dens S μ x| ∂μ := by
  have hr := integrable_dens R μ
  have hs := integrable_dens S μ
  have hd : Integrable (fun x => dens R μ x - dens S μ x) μ := hr.sub hs
  have hd' : Integrable (fun x => |dens R μ x - dens S μ x|) μ := hd.abs
  have hset : ∀ A : Set X, MeasurableSet A →
      (R A).toReal - (S A).toReal = ∫ x in A, (dens R μ x - dens S μ x) ∂μ := by
    intro A _
    rw [integral_sub hr.integrableOn hs.integrableOn]
    unfold dens
    rw [Measure.setIntegral_toReal_rnDeriv hR, Measure.setIntegral_toReal_rnDeriv hS]
    rfl
  have h0 : ∫ x, (dens R μ x - dens S μ x) ∂μ = 0 := by
    have := hset Set.univ MeasurableSet.univ
    rw [setIntegral_univ] at this
    rw [← this]; simp
  have hpos : ∫ x, |dens R μ x - dens S μ x| ∂μ
      = 2 * ∫ x, max (dens R μ x - dens S μ x) 0 ∂μ := by
    have e : (fun x => |dens R μ x - dens S μ x|)
        = fun x => 2 * max (dens R μ x - dens S μ x) 0 - (dens R μ x - dens S μ x) := by
      funext x
      rcases le_total (dens R μ x - dens S μ x) 0 with h | h
      · rw [max_eq_right h, abs_of_nonpos h]; ring
      · rw [max_eq_left h, abs_of_nonneg h]; ring
    rw [e, integral_sub (hd.pos_part.const_mul 2) hd, h0, integral_const_mul, sub_zero]
  rw [hpos]
  congr 1
  have hup : ∀ A : Set X, MeasurableSet A →
      (R A).toReal - (S A).toReal ≤ ∫ x, max (dens R μ x - dens S μ x) 0 ∂μ := by
    intro A hA
    rw [hset A hA]
    calc ∫ x in A, (dens R μ x - dens S μ x) ∂μ
        ≤ ∫ x in A, max (dens R μ x - dens S μ x) 0 ∂μ :=
          integral_mono hd.integrableOn hd.pos_part.integrableOn fun x => le_max_left _ _
      _ ≤ _ := setIntegral_le_integral hd.pos_part (ae_of_all _ fun x => le_max_right _ _)
  apply le_antisymm
  · have : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
    refine ciSup_le fun s => ?_
    rw [abs_le]
    refine ⟨?_, hup s.1 s.2⟩
    have h1 := hup s.1ᶜ s.2.compl
    have h2 : (R s.1ᶜ).toReal = 1 - (R s.1).toReal := probReal_compl_eq_one_sub s.2
    have h3 : (S s.1ᶜ).toReal = 1 - (S s.1).toReal := probReal_compl_eq_one_sub s.2
    linarith
  · have hA : MeasurableSet {x | dens S μ x < dens R μ x} :=
      measurableSet_lt (measurable_dens S μ) (measurable_dens R μ)
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (le_tv R S _ hA))
    rw [hset _ hA, ← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases h : dens S μ x < dens R μ x
    · have hm : x ∈ {x | dens S μ x < dens R μ x} := h
      simp only [Set.indicator_of_mem hm]
      exact max_eq_left (by linarith)
    · have hm : x ∉ {x | dens S μ x < dens R μ x} := h
      simp only [Set.indicator_of_notMem hm]
      exact max_eq_right (by linarith [not_lt.1 h])

/-- the TV gap as an integral of a nonnegative function -/
lemma tv_gap (R S μ : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S] [SigmaFinite μ]
    (hR : R ≪ μ) (hS : S ≪ μ) (c : ℝ) (ψ : X → ℝ) (hψ : Measurable ψ) (hb : ∀ x, |ψ x| ≤ c) :
    Integrable (fun x => c * |dens R μ x - dens S μ x| - ψ x * (dens R μ x - dens S μ x)) μ ∧
    (∀ x, 0 ≤ c * |dens R μ x - dens S μ x| - ψ x * (dens R μ x - dens S μ x)) ∧
    2 * c * tvDist R S - ((∫ x, ψ x ∂(R)) - ∫ x, ψ x ∂S)
      = ∫ x, (c * |dens R μ x - dens S μ x| - ψ x * (dens R μ x - dens S μ x)) ∂μ := by
  have hr := integrable_dens R μ
  have hs := integrable_dens S μ
  have hd : Integrable (fun x => dens R μ x - dens S μ x) μ := hr.sub hs
  have h1 : Integrable (fun x => c * |dens R μ x - dens S μ x|) μ := hd.abs.const_mul c
  have h2 : ∀ (T : Measure X) [IsProbabilityMeasure T],
      Integrable (fun x => dens T μ x * ψ x) μ := by
    intro T _
    exact (integrable_dens T μ).mul_bdd hψ.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have h3 : Integrable (fun x => ψ x * (dens R μ x - dens S μ x)) μ := by
    refine ((h2 R).sub (h2 S)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]; ring
  refine ⟨h1.sub h3, fun x => ?_, ?_⟩
  · have : ψ x * (dens R μ x - dens S μ x) ≤ c * |dens R μ x - dens S μ x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
    linarith
  · rw [integral_sub h1 h3, integral_const_mul, ← two_tv R S μ hR hS,
      ← integral_dens_mul R μ hR ψ, ← integral_dens_mul S μ hS ψ, ← integral_sub (h2 R) (h2 S)]
    have : ∫ x, ψ x * (dens R μ x - dens S μ x) ∂μ
        = ∫ x, (dens R μ x * ψ x - dens S μ x * ψ x) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by simp only; ring)
    rw [this]; ring

/-! ### the dual functional on bounded functions -/

noncomputable def AA (P : Measure X) (α : ℝ) (φ : X → ℝ) : ℝ := ∫ x, Real.exp (-φ x / α) ∂P
noncomputable def BB (Q : Measure X) (α : ℝ) (φ : X → ℝ) : ℝ := ∫ x, Real.exp (φ x / (1 - α)) ∂Q
noncomputable def GG (P Q : Measure X) (α : ℝ) (φ : X → ℝ) : ℝ :=
  -α * Real.log (AA P α φ) - (1 - α) * Real.log (BB Q α φ)
noncomputable def Rm (P : Measure X) (α : ℝ) (φ : X → ℝ) : Measure X :=
  P.tilted (fun x => -φ x / α)
noncomputable def Sm (Q : Measure X) (α : ℝ) (φ : X → ℝ) : Measure X :=
  Q.tilted (fun x => φ x / (1 - α))

lemma abs_neg_div (α c : ℝ) (hα : 0 < α) (φ : X → ℝ) (hb : ∀ x, |φ x| ≤ c) (x : X) :
    |-φ x / α| ≤ c / α := by
  rw [abs_div, abs_neg, abs_of_pos hα]
  exact div_le_div_of_nonneg_right (hb x) hα.le

lemma abs_pos_div (α c : ℝ) (hα : 0 < α) (φ : X → ℝ) (hb : ∀ x, |φ x| ≤ c) (x : X) :
    |φ x / α| ≤ c / α := by
  rw [abs_div, abs_of_pos hα]
  exact div_le_div_of_nonneg_right (hb x) hα.le

section
variable (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (α c : ℝ)
  (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ) (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ c)
include hα hφ hb

omit [IsProbabilityMeasure Q] in
lemma intA : Integrable (fun x => Real.exp (-φ x / α)) P :=
  integrable_exp_bdd P _ (hφ.neg.div_const _) (c / α) (abs_neg_div α c hα.1 φ hb)

omit [IsProbabilityMeasure P] in
lemma intB : Integrable (fun x => Real.exp (φ x / (1 - α))) Q :=
  integrable_exp_bdd Q _ (hφ.div_const _) (c / (1 - α))
    (abs_pos_div (1 - α) c (by linarith [hα.2]) φ hb)

omit [IsProbabilityMeasure Q] in
lemma AA_pos : 0 < AA P α φ := integral_exp_pos (intA P α c hα φ hφ hb)

omit [IsProbabilityMeasure P] in
lemma BB_pos : 0 < BB Q α φ := integral_exp_pos (intB Q α c hα φ hφ hb)

omit [IsProbabilityMeasure Q] in
lemma Rm_prob : IsProbabilityMeasure (Rm P α φ) :=
  isProbabilityMeasure_tilted (intA P α c hα φ hφ hb)

omit [IsProbabilityMeasure P] in
lemma Sm_prob : IsProbabilityMeasure (Sm Q α φ) :=
  isProbabilityMeasure_tilted (intB Q α c hα φ hφ hb)

omit [IsProbabilityMeasure Q] in
lemma Rm_kl_ne_top : klDiv (Rm P α φ) P ≠ ⊤ :=
  klDiv_tilted_ne_top P _ (hφ.neg.div_const _) (c / α) (abs_neg_div α c hα.1 φ hb)

omit [IsProbabilityMeasure P] in
lemma Sm_kl_ne_top : klDiv (Sm Q α φ) Q ≠ ⊤ :=
  klDiv_tilted_ne_top Q _ (hφ.div_const _) (c / (1 - α))
    (abs_pos_div (1 - α) c (by linarith [hα.2]) φ hb)

/-- the basic identity -/
lemma identity (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hR : klDiv R P ≠ ⊤) (hS : klDiv S Q ≠ ⊤) :
    α * (klDiv R P).toReal + (1 - α) * (klDiv S Q).toReal + 2 * c * tvDist R S
      = GG P Q α φ + α * (klDiv R (Rm P α φ)).toReal + (1 - α) * (klDiv S (Sm Q α φ)).toReal
        + (2 * c * tvDist R S - ((∫ x, φ x ∂(R)) - ∫ x, φ x ∂S)) := by
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have g1 := (gibbs R P (fun x => -φ x / α) (hφ.neg.div_const α) (c / α) (abs_neg_div α c hα.1 φ hb) hR).2
  have g2 := (gibbs S Q _ (hφ.div_const (1 - α)) (c / (1 - α))
    (abs_pos_div (1 - α) c h1α φ hb) hS).2
  have e1 : ∫ x, -φ x / α ∂(R) = -(∫ x, φ x ∂(R)) / α := by
    rw [integral_div, integral_neg]
  have e2 : ∫ x, φ x / (1 - α) ∂S = (∫ x, φ x ∂S) / (1 - α) := integral_div _ _
  rw [g1, g2, e1, e2]
  unfold GG AA BB Rm Sm
  have := hα.1.ne'
  have := h1α.ne'
  field_simp
  ring

end

lemma alphaTilde_nonneg (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ alphaTilde α :=
  le_min hα.1 (by linarith [hα.2])

lemma klTvObj_eq (ε : ℝ) (hε : 0 ≤ ε) (P Q R S : Measure X) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hR : klDiv R P ≠ ⊤) (hS : klDiv S Q ≠ ⊤) :
    klTvObj ε P Q α R S = ENNReal.ofReal (α * (klDiv R P).toReal + (1 - α) * (klDiv S Q).toReal
      + alphaTilde α * ε * tvDist R S) := by
  have h1 : 0 ≤ 1 - α := by linarith [hα.2]
  have h2 : 0 ≤ alphaTilde α * ε * tvDist R S :=
    mul_nonneg (mul_nonneg (alphaTilde_nonneg α hα) hε) (tv_nonneg _ _)
  unfold klTvObj
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hα.1 ENNReal.toReal_nonneg)
      (mul_nonneg h1 ENNReal.toReal_nonneg)) h2,
    ENNReal.ofReal_add (mul_nonneg hα.1 ENNReal.toReal_nonneg)
      (mul_nonneg h1 ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hα.1, ENNReal.ofReal_mul h1, ENNReal.ofReal_toReal hR,
    ENNReal.ofReal_toReal hS]

lemma klTvObj_toReal (ε : ℝ) (hε : 0 ≤ ε) (P Q R S : Measure X) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hR : klDiv R P ≠ ⊤) (hS : klDiv S Q ≠ ⊤) :
    (klTvObj ε P Q α R S).toReal = α * (klDiv R P).toReal + (1 - α) * (klDiv S Q).toReal
      + alphaTilde α * ε * tvDist R S := by
  rw [klTvObj_eq ε hε P Q R S α hα hR hS, ENNReal.toReal_ofReal]
  have h1 : 0 ≤ 1 - α := by linarith [hα.2]
  exact add_nonneg (add_nonneg (mul_nonneg hα.1 ENNReal.toReal_nonneg)
      (mul_nonneg h1 ENNReal.toReal_nonneg))
    (mul_nonneg (mul_nonneg (alphaTilde_nonneg α hα) hε) (tv_nonneg _ _))

lemma klTvObj_top (ε : ℝ) (P Q R S : Measure X) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : klDiv R P = ⊤ ∨ klDiv S Q = ⊤) : klTvObj ε P Q α R S = ⊤ := by
  have h1 : ENNReal.ofReal α ≠ 0 := by simpa using hα.1
  have h2 : ENNReal.ofReal (1 - α) ≠ 0 := by simpa using hα.2
  unfold klTvObj
  rcases h with h | h
  · rw [h, ENNReal.mul_top h1, top_add, top_add]
  · rw [h, ENNReal.mul_top h2, add_top, top_add]

lemma kl_ne_top_of_obj (ε : ℝ) (P Q R S : Measure X) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (h : klTvObj ε P Q α R S ≠ ⊤) : klDiv R P ≠ ⊤ ∧ klDiv S Q ≠ ⊤ :=
  ⟨fun h' => h (klTvObj_top ε P Q R S α hα (Or.inl h')),
   fun h' => h (klTvObj_top ε P Q R S α hα (Or.inr h'))⟩

noncomputable def cc (ε α : ℝ) : ℝ := alphaTilde α * ε / 2

lemma two_cc (ε α : ℝ) : 2 * cc ε α = alphaTilde α * ε := by unfold cc; ring

lemma cc_pos (ε α : ℝ) (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < cc ε α := by
  have : 0 < alphaTilde α := lt_min hα.1 (by linarith [hα.2])
  unfold cc; positivity

/-- weak duality -/
lemma weak (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ cc ε α) (R S : Measure X) [IsProbabilityMeasure R]
    [IsProbabilityMeasure S] :
    ENNReal.ofReal (GG P Q α φ) ≤ klTvObj ε P Q α R S := by
  by_cases h : klTvObj ε P Q α R S = ⊤
  · rw [h]; exact le_top
  obtain ⟨hR, hS⟩ := kl_ne_top_of_obj ε P Q R S α hα h
  rw [klTvObj_eq ε hε.le P Q R S α (Set.Ioo_subset_Icc_self hα) hR hS]
  apply ENNReal.ofReal_le_ofReal
  have hid := identity P Q α (cc ε α) hα φ hφ hb R S hR hS
  have hg := tv_gap R S (R + S) (Measure.AbsolutelyContinuous.rfl.add_right S)
    (by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right R) (cc ε α) φ hφ hb
  have hg0 := integral_nonneg_of_ae (μ := R + S) (ae_of_all _ hg.2.1)
  rw [← hg.2.2] at hg0
  have h1 : 0 ≤ α * (klDiv R (Rm P α φ)).toReal :=
    mul_nonneg hα.1.le ENNReal.toReal_nonneg
  have h2 : 0 ≤ (1 - α) * (klDiv S (Sm Q α φ)).toReal :=
    mul_nonneg (by linarith [hα.2]) ENNReal.toReal_nonneg
  rw [← two_cc ε α]
  linarith

lemma weak_inf (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ cc ε α) :
    ENNReal.ofReal (GG P Q α φ) ≤ klTvInf ε P Q α :=
  le_iInf fun R => le_iInf fun S => weak ε hε P Q α hα φ hφ hb R S

lemma klTvInf_le (ε : ℝ) (P Q : Measure X) (α : ℝ) (R S : Measure X) (hR : IsProbabilityMeasure R)
    (hS : IsProbabilityMeasure S) : klTvInf ε P Q α ≤ klTvObj ε P Q α R S :=
  iInf_le_of_le ⟨R, hR⟩ (iInf_le_of_le ⟨S, hS⟩ le_rfl)

/-! ### the self-consistent clipped log-likelihood ratio -/

noncomputable def LL (P Q : Measure X) (x : X) : EReal :=
  ENNReal.log (P.rnDeriv (P + Q) x / Q.rnDeriv (P + Q) x)

noncomputable def Phi (c β t : ℝ) (L : EReal) : ℝ :=
  β * (min ((c / β - t : ℝ) : EReal) (max ((-c / β - t : ℝ) : EReal) L)).toReal + β * t

noncomputable def phi (ε : ℝ) (P Q : Measure X) (α t : ℝ) (x : X) : ℝ :=
  Phi (cc ε α) (α * (1 - α)) t (LL P Q x)

lemma Phi_top (c β t : ℝ) (hβ : β ≠ 0) : Phi c β t ⊤ = c := by
  unfold Phi
  rw [max_eq_right le_top, min_eq_left le_top, EReal.toReal_coe]
  field_simp
  ring

lemma Phi_bot (c β t : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) : Phi c β t ⊥ = -c := by
  unfold Phi
  have h : (-c / β - t) ≤ c / β - t := by
    have : -c / β ≤ c / β := div_le_div_of_nonneg_right (by linarith) hβ.le
    linarith
  rw [max_eq_left bot_le, min_eq_right (EReal.coe_le_coe_iff.2 h), EReal.toReal_coe]
  have := hβ.ne'
  field_simp
  ring

lemma Phi_coe (c β t l : ℝ) (hβ : 0 < β) : Phi c β t (l : EReal) = min c (max (-c) (β * (l + t))) := by
  unfold Phi
  rw [← EReal.coe_strictMono.monotone.map_max, ← EReal.coe_strictMono.monotone.map_min,
    EReal.toReal_coe]
  have e1 : β * (c / β - t) = c - β * t := by field_simp
  have e2 : β * (-c / β - t) = -c - β * t := by field_simp
  rw [mul_min_of_nonneg _ _ hβ.le, mul_max_of_nonneg _ _ hβ.le, e1, e2, ← min_add_add_right,
    ← max_add_add_right]
  congr 1
  · ring
  · congr 1 <;> ring

lemma abs_Phi (c β t : ℝ) (hc : 0 ≤ c) (hβ : 0 < β) (L : EReal) : |Phi c β t L| ≤ c := by
  induction L using EReal.rec with
  | bot => rw [Phi_bot c β t hc hβ, abs_neg, abs_of_nonneg hc]
  | coe l =>
    rw [Phi_coe c β t l hβ, abs_le]
    exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  | top => rw [Phi_top c β t hβ.ne', abs_of_nonneg hc]

lemma beta_pos (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < α * (1 - α) :=
  mul_pos hα.1 (by linarith [hα.2])

lemma abs_phi (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (t : ℝ) (x : X) : |phi ε P Q α t x| ≤ cc ε α :=
  abs_Phi _ _ _ (cc_pos ε α hε hα).le (beta_pos α hα) _

lemma measurable_LL (P Q : Measure X) : Measurable (LL P Q) :=
  ((Measure.measurable_rnDeriv P (P + Q)).div (Measure.measurable_rnDeriv Q (P + Q))).ennreal_log

lemma measurable_phi (ε : ℝ) (P Q : Measure X) (α t : ℝ) : Measurable (phi ε P Q α t) := by
  unfold phi Phi
  refine Measurable.add (Measurable.const_mul ?_ _) measurable_const
  exact (measurable_const.min (measurable_const.max (measurable_LL P Q))).ereal_toReal

/-- continuity of `phi` along sequences -/
lemma tendsto_phi (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) (α t : ℕ → ℝ) (α₀ t₀ : ℝ)
    (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1) (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀)) (x : X) :
    Tendsto (fun n => phi ε P Q (α n) (t n) x) atTop (𝓝 (phi ε P Q α₀ t₀ x)) := by
  have hc : Tendsto (fun n => cc ε (α n)) atTop (𝓝 (cc ε α₀)) := by
    unfold cc alphaTilde
    exact ((h1.min (tendsto_const_nhds.sub h1)).mul_const ε).div_const 2
  have hβ : Tendsto (fun n => α n * (1 - α n)) atTop (𝓝 (α₀ * (1 - α₀))) :=
    h1.mul (tendsto_const_nhds.sub h1)
  unfold phi
  generalize LL P Q x = L
  induction L using EReal.rec with
  | bot =>
    rw [Phi_bot _ _ _ (cc_pos ε α₀ hε hα₀).le (beta_pos α₀ hα₀)]
    refine hc.neg.congr fun n => ?_
    rw [Phi_bot _ _ _ (cc_pos ε (α n) hε (hα n)).le (beta_pos (α n) (hα n))]
  | coe l =>
    rw [Phi_coe _ _ _ _ (beta_pos α₀ hα₀)]
    refine (hc.min (hc.neg.max (hβ.mul (tendsto_const_nhds.add h2)))).congr fun n => ?_
    rw [Phi_coe _ _ _ _ (beta_pos (α n) (hα n))]
  | top =>
    rw [Phi_top _ _ _ (beta_pos α₀ hα₀).ne']
    refine hc.congr fun n => ?_
    rw [Phi_top _ _ _ (beta_pos (α n) (hα n)).ne']

/-- uniform bound `cc/α ≤ ε/2` -/
lemma cc_div_le (ε α : ℝ) (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    cc ε α / α ≤ ε / 2 ∧ cc ε α / (1 - α) ≤ ε / 2 := by
  have h1 : 0 < 1 - α := by linarith [hα.2]
  unfold cc alphaTilde
  constructor
  · rw [div_le_iff₀ hα.1]
    have := mul_le_mul_of_nonneg_right (min_le_left α (1 - α)) hε.le
    linarith
  · rw [div_le_iff₀ h1]
    have := mul_le_mul_of_nonneg_right (min_le_right α (1 - α)) hε.le
    linarith

lemma cc_le (ε α : ℝ) (hε : 0 < ε) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : cc ε α ≤ ε := by
  have h1 : alphaTilde α ≤ 1 := (min_le_left _ _).trans hα.2.le
  have := mul_le_mul_of_nonneg_right h1 hε.le
  unfold cc; linarith

/-- dominated convergence along `phi` -/
lemma tendsto_int (ε : ℝ) (hε : 0 < ε) (P Q μ : Measure X) [IsFiniteMeasure μ] (α t : ℕ → ℝ)
    (α₀ t₀ : ℝ) (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1) (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀))
    (F : ℕ → X → ℝ) (F₀ : X → ℝ) (hF : ∀ n, Measurable (F n)) (C : ℝ) (hC : ∀ n x, |F n x| ≤ C)
    (hlim : ∀ x, Tendsto (fun n => phi ε P Q (α n) (t n) x) atTop (𝓝 (phi ε P Q α₀ t₀ x)) →
      Tendsto (fun n => F n x) atTop (𝓝 (F₀ x))) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, F₀ x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => (hF n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC n x)
    (ae_of_all _ fun x => hlim x (tendsto_phi ε hε P Q α t α₀ t₀ hα hα₀ h1 h2 x))

noncomputable def At (ε : ℝ) (P Q : Measure X) (α t : ℝ) : ℝ := AA P α (phi ε P Q α t)
noncomputable def Bt (ε : ℝ) (P Q : Measure X) (α t : ℝ) : ℝ := BB Q α (phi ε P Q α t)

section sol
variable (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
include hε

lemma abs_expA (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    |-phi ε P Q α t x / α| ≤ ε / 2 :=
  (abs_neg_div α (cc ε α) hα.1 _ (abs_phi ε hε P Q α hα t) x).trans (cc_div_le ε α hε hα).1

lemma abs_expB (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (x : X) :
    |phi ε P Q α t x / (1 - α)| ≤ ε / 2 :=
  (abs_pos_div (1 - α) (cc ε α) (by linarith [hα.2]) _ (abs_phi ε hε P Q α hα t) x).trans
    (cc_div_le ε α hε hα).2

omit [IsProbabilityMeasure Q] in
lemma abs_logA (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) [IsProbabilityMeasure Q] :
    |Real.log (At ε P Q α t)| ≤ ε / 2 := by
  have hi := integrable_exp_bdd P _ ((measurable_phi ε P Q α t).neg.div_const α) (ε / 2)
    (abs_expA ε hε P Q α t hα)
  have hlo : Real.exp (-(ε / 2)) ≤ At ε P Q α t := by
    have := integral_mono (integrable_const (Real.exp (-(ε / 2)))) hi
      (fun x => Real.exp_le_exp.2 (neg_le_of_abs_le (abs_expA ε hε P Q α t hα x)))
    simpa [At, AA] using this
  have hhi : At ε P Q α t ≤ Real.exp (ε / 2) := by
    have := integral_mono hi (integrable_const (Real.exp (ε / 2)))
      (fun x => Real.exp_le_exp.2 (le_of_abs_le (abs_expA ε hε P Q α t hα x)))
    simpa [At, AA] using this
  have hpos : 0 < At ε P Q α t := (Real.exp_pos _).trans_le hlo
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 hlo, (Real.log_le_iff_le_exp hpos).2 hhi⟩

omit [IsProbabilityMeasure P] in
lemma abs_logB (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) [IsProbabilityMeasure P] :
    |Real.log (Bt ε P Q α t)| ≤ ε / 2 := by
  have hi := integrable_exp_bdd Q _ ((measurable_phi ε P Q α t).div_const (1 - α)) (ε / 2)
    (abs_expB ε hε P Q α t hα)
  have hlo : Real.exp (-(ε / 2)) ≤ Bt ε P Q α t := by
    have := integral_mono (integrable_const (Real.exp (-(ε / 2)))) hi
      (fun x => Real.exp_le_exp.2 (neg_le_of_abs_le (abs_expB ε hε P Q α t hα x)))
    simpa [Bt, BB] using this
  have hhi : Bt ε P Q α t ≤ Real.exp (ε / 2) := by
    have := integral_mono hi (integrable_const (Real.exp (ε / 2)))
      (fun x => Real.exp_le_exp.2 (le_of_abs_le (abs_expB ε hε P Q α t hα x)))
    simpa [Bt, BB] using this
  have hpos : 0 < Bt ε P Q α t := (Real.exp_pos _).trans_le hlo
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le hpos).2 hlo, (Real.log_le_iff_le_exp hpos).2 hhi⟩

omit [IsProbabilityMeasure Q] in
lemma At_pos (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < At ε P Q α t :=
  AA_pos P α (cc ε α) hα _ (measurable_phi ε P Q α t) (abs_phi ε hε P Q α hα t)

omit [IsProbabilityMeasure P] in
lemma Bt_pos (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < Bt ε P Q α t :=
  BB_pos Q α (cc ε α) hα _ (measurable_phi ε P Q α t) (abs_phi ε hε P Q α hα t)

lemma tendsto_At (α t : ℕ → ℝ) (α₀ t₀ : ℝ) (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1)
    (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1) (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => At ε P Q (α n) (t n)) atTop (𝓝 (At ε P Q α₀ t₀)) := by
  refine tendsto_int ε hε P Q P α t α₀ t₀ hα hα₀ h1 h2
    (fun n x => Real.exp (-phi ε P Q (α n) (t n) x / α n)) _
    (fun n => Real.measurable_exp.comp ((measurable_phi ε P Q _ _).neg.div_const _))
    (Real.exp (ε / 2)) (fun n x => ?_) (fun x hx => ?_)
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (abs_expA ε hε P Q _ _ (hα n) x))
  · exact (Real.continuous_exp.tendsto _).comp (hx.neg.div h1 hα₀.1.ne')

lemma tendsto_Bt (α t : ℕ → ℝ) (α₀ t₀ : ℝ) (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1)
    (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1) (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => Bt ε P Q (α n) (t n)) atTop (𝓝 (Bt ε P Q α₀ t₀)) := by
  have h10 : 1 - α₀ ≠ 0 := by have := hα₀.2; intro h; linarith
  refine tendsto_int ε hε P Q Q α t α₀ t₀ hα hα₀ h1 h2
    (fun n x => Real.exp (phi ε P Q (α n) (t n) x / (1 - α n))) _
    (fun n => Real.measurable_exp.comp ((measurable_phi ε P Q _ _).div_const _))
    (Real.exp (ε / 2)) (fun n x => ?_) (fun x hx => ?_)
  · rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (le_of_abs_le (abs_expB ε hε P Q _ _ (hα n) x))
  · exact (Real.continuous_exp.tendsto _).comp (hx.div (tendsto_const_nhds.sub h1) h10)

/-- `t` solves the balancing equation -/
def IsSol (ε : ℝ) (P Q : Measure X) (α t : ℝ) : Prop :=
  t = Real.log (Bt ε P Q α t) - Real.log (At ε P Q α t)

lemma sol_bound (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (h : IsSol ε P Q α t) : t ∈ Set.Icc (-ε) ε := by
  have h1 := abs_le.1 (abs_logA ε hε P Q α t hα)
  have h2 := abs_le.1 (abs_logB ε hε P Q α t hα)
  unfold IsSol at h
  exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩

lemma exists_sol (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) : ∃ t, IsSol ε P Q α t := by
  set h : ℝ → ℝ := fun t => t - (Real.log (Bt ε P Q α t) - Real.log (At ε P Q α t)) with hh
  have hcont : Continuous h := by
    refine continuous_iff_seqContinuous.2 fun u t₀ hu => ?_
    have hA := tendsto_At ε hε P Q (fun _ => α) u α t₀ (fun _ => hα) hα tendsto_const_nhds hu
    have hB := tendsto_Bt ε hε P Q (fun _ => α) u α t₀ (fun _ => hα) hα tendsto_const_nhds hu
    exact hu.sub ((hB.log (Bt_pos ε hε P Q α t₀ hα).ne').sub (hA.log (At_pos ε hε P Q α t₀ hα).ne'))
  have hlo : h (-ε - 1) ≤ 0 := by
    have h1 := abs_le.1 (abs_logA ε hε P Q α (-ε - 1) hα)
    have h2 := abs_le.1 (abs_logB ε hε P Q α (-ε - 1) hα)
    simp only [hh]; linarith [h1.2, h2.1]
  have hhi : 0 ≤ h (ε + 1) := by
    have h1 := abs_le.1 (abs_logA ε hε P Q α (ε + 1) hα)
    have h2 := abs_le.1 (abs_logB ε hε P Q α (ε + 1) hα)
    simp only [hh]; linarith [h1.1, h2.2]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -ε - 1 ≤ ε + 1) hcont.continuousOn
    ⟨hlo, hhi⟩
  exact ⟨t, by unfold IsSol; simp only [hh] at ht; linarith⟩

end sol

/-! ### densities of the tilted measures and the first order condition -/

lemma dens_tilted (P ρ : Measure X) [SigmaFinite P] [SigmaFinite ρ] (g : X → ℝ)
    (hg : Measurable g) :
    ∀ᵐ x ∂ρ, dens (P.tilted g) ρ x = Real.exp (g x) / (∫ z, Real.exp (g z) ∂P) * dens P ρ x :=
  toReal_rnDeriv_tilted_left P hg.aemeasurable

section dens
variable (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma acP : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
lemma acQ : Q ≪ P + Q := by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P

lemma ae_pq : ∀ᵐ x ∂(P + Q), P.rnDeriv (P + Q) x ≠ ⊤ ∧ Q.rnDeriv (P + Q) x ≠ ⊤ ∧
    dens P (P + Q) x + dens Q (P + Q) x = 1 := by
  filter_upwards [Measure.rnDeriv_lt_top P (P + Q), Measure.rnDeriv_lt_top Q (P + Q),
    Measure.rnDeriv_add P Q (P + Q), Measure.rnDeriv_self (P + Q)] with x h1 h2 h3 h4
  refine ⟨h1.ne, h2.ne, ?_⟩
  unfold dens
  rw [← ENNReal.toReal_add h1.ne h2.ne]
  rw [h4, Pi.add_apply] at h3
  rw [← h3]; simp

end dens

/-- pointwise first order condition -/
lemma foc_point (c β t : ℝ) (hc : 0 < c) (hβ : 0 < β) (p q : ℝ≥0∞) (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    (Phi c β t (ENNReal.log (p / q)) < c →
      p.toReal ≤ q.toReal * Real.exp (Phi c β t (ENNReal.log (p / q)) / β - t)) ∧
    (-c < Phi c β t (ENNReal.log (p / q)) →
      q.toReal * Real.exp (Phi c β t (ENNReal.log (p / q)) / β - t) ≤ p.toReal) := by
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hp0 : p = 0
    · subst hp0; simp
    rw [ENNReal.div_zero hp0, ENNReal.log_top, Phi_top c β t hβ.ne']
    simp
  by_cases hp0 : p = 0
  · subst hp0
    rw [ENNReal.zero_div, ENNReal.log_zero, Phi_bot c β t hc.le hβ]
    exact ⟨fun _ => by rw [ENNReal.toReal_zero]; positivity,
      fun h => absurd h (lt_irrefl _)⟩
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hl : ENNReal.log (p / q) = ((Real.log (p.toReal / q.toReal) : ℝ) : EReal) := by
    have : p / q = ENNReal.ofReal (p.toReal / q.toReal) := by
      rw [ENNReal.ofReal_div_of_pos hq', ENNReal.ofReal_toReal hp, ENNReal.ofReal_toReal hq]
    rw [this, ENNReal.log_ofReal_of_pos (div_pos hp' hq')]
  rw [hl, Phi_coe c β t _ hβ]
  set l := Real.log (p.toReal / q.toReal) with hldef
  have hpl : p.toReal = q.toReal * Real.exp l := by
    rw [hldef, Real.exp_log (div_pos hp' hq')]; field_simp
  set f := min c (max (-c) (β * (l + t))) with hf
  constructor
  · intro h
    have hm : max (-c) (β * (l + t)) < c := by
      by_contra hh
      rw [hf, min_eq_left (not_lt.1 hh)] at h
      exact lt_irrefl _ h
    have : β * (l + t) ≤ f := by
      rw [hf, min_eq_right hm.le]; exact le_max_right _ _
    rw [hpl]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hq'.le
    have : l + t ≤ f / β := by rw [le_div_iff₀ hβ]; linarith
    linarith
  · intro h
    have : f ≤ β * (l + t) := by
      rcases le_total (-c) (β * (l + t)) with h' | h'
      · rw [hf, max_eq_right h']; exact min_le_right _ _
      · rw [hf, max_eq_left h', min_eq_right (by linarith)] at h
        exact absurd h (lt_irrefl _)
    rw [hpl]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hq'.le
    have : f / β ≤ l + t := by rw [div_le_iff₀ hβ]; linarith
    linarith

/-- the comparison of `r = e^{-v/α} p / A` and `s = e^{v/(1-α)} q / B` -/
lemma rs_iff (α v A B p q : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hA : 0 < A) (hB : 0 < B) :
    (p ≤ q * Real.exp (v / (α * (1 - α)) - (Real.log B - Real.log A)) ↔
      Real.exp (-v / α) / A * p ≤ Real.exp (v / (1 - α)) / B * q) ∧
    (q * Real.exp (v / (α * (1 - α)) - (Real.log B - Real.log A)) ≤ p ↔
      Real.exp (v / (1 - α)) / B * q ≤ Real.exp (-v / α) / A * p) := by
  have h1 : α ≠ 0 := hα.1.ne'
  have h2 : 1 - α ≠ 0 := by have := hα.2; intro h; linarith
  have e : Real.exp (v / (α * (1 - α)) - (Real.log B - Real.log A))
      = Real.exp (v / (1 - α)) / Real.exp (-v / α) * (A / B) := by
    have : v / (α * (1 - α)) = v / (1 - α) - -v / α := by field_simp; ring
    rw [this, Real.exp_sub, Real.exp_sub (Real.log B), Real.exp_log hA, Real.exp_log hB,
      Real.exp_sub]
    field_simp
  have key : Real.exp (v / (1 - α)) / B * q
      = Real.exp (-v / α) / A * (q * Real.exp (v / (α * (1 - α)) - (Real.log B - Real.log A))) := by
    rw [e]
    have := (Real.exp_pos (-v / α)).ne'
    have := hA.ne'
    have := hB.ne'
    field_simp
  have hk : 0 < Real.exp (-v / α) / A := div_pos (Real.exp_pos _) hA
  rw [key]
  exact ⟨(mul_le_mul_iff_right₀ hk).symm, (mul_le_mul_iff_right₀ hk).symm⟩

/-- the solution saturates the TV bound -/
lemma tv_saturate (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : IsSol ε P Q α t) :
    2 * cc ε α * tvDist (Rm P α (phi ε P Q α t)) (Sm Q α (phi ε P Q α t))
      = (∫ x, phi ε P Q α t x ∂(Rm P α (phi ε P Q α t)))
        - ∫ x, phi ε P Q α t x ∂(Sm Q α (phi ε P Q α t)) := by
  set φ := phi ε P Q α t with hφ
  have hm : Measurable φ := measurable_phi ε P Q α t
  have hb : ∀ x, |φ x| ≤ cc ε α := abs_phi ε hε P Q α hα t
  have := Rm_prob P α (cc ε α) hα φ hm hb
  have := Sm_prob Q α (cc ε α) hα φ hm hb
  have hR : Rm P α φ ≪ P + Q := (tilted_absolutelyContinuous P _).trans (acP P Q)
  have hS : Sm Q α φ ≪ P + Q := (tilted_absolutelyContinuous Q _).trans (acQ P Q)
  have hg := tv_gap (Rm P α φ) (Sm Q α φ) (P + Q) hR hS (cc ε α) φ hm hb
  rw [← sub_eq_zero, hg.2.2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [dens_tilted P (P + Q) (fun x => -φ x / α) (hm.neg.div_const _),
    dens_tilted Q (P + Q) (fun x => φ x / (1 - α)) (hm.div_const _), ae_pq P Q] with x h1 h2 h3
  have hr : dens (Rm P α φ) (P + Q) x
      = Real.exp (-φ x / α) / At ε P Q α t * dens P (P + Q) x := h1
  have hs : dens (Sm Q α φ) (P + Q) x
      = Real.exp (φ x / (1 - α)) / Bt ε P Q α t * dens Q (P + Q) x := h2
  have hfoc := foc_point (cc ε α) (α * (1 - α)) t (cc_pos ε α hε hα) (beta_pos α hα)
    _ _ h3.1 h3.2.1
  change (φ x < cc ε α → dens P (P + Q) x ≤ dens Q (P + Q) x * Real.exp (φ x / (α * (1 - α)) - t))
    ∧ (-(cc ε α) < φ x →
      dens Q (P + Q) x * Real.exp (φ x / (α * (1 - α)) - t) ≤ dens P (P + Q) x) at hfoc
  have hiff := rs_iff α (φ x) _ _ (dens P (P + Q) x) (dens Q (P + Q) x) hα
    (At_pos ε hε P Q α t hα) (Bt_pos ε hε P Q α t hα)
  have ht' : Real.log (Bt ε P Q α t) - Real.log (At ε P Q α t) = t := ht.symm
  rw [ht', ← hr, ← hs] at hiff
  simp only [Pi.zero_apply]
  have hbx := abs_le.1 (hb x)
  rcases lt_trichotomy (dens (Rm P α φ) (P + Q) x) (dens (Sm Q α φ) (P + Q) x) with h | h | h
  · have hv : φ x = -(cc ε α) := by
      rcases hbx.1.eq_or_lt with h' | h'
      · exact h'.symm
      exact absurd (hiff.2.1 (hfoc.2 h')) (not_le.2 h)
    rw [hv, abs_of_neg (sub_neg.2 h)]; ring
  · rw [h]; simp
  · have hv : φ x = cc ε α := by
      rcases hbx.2.eq_or_lt with h' | h'
      · exact h'
      exact absurd (hiff.1.1 (hfoc.1 h')) (not_le.2 h)
    rw [hv, abs_of_pos (sub_pos.2 h)]; ring

/-- value of the primal at the solution -/
lemma primal_at_sol (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : IsSol ε P Q α t) :
    klTvObj ε P Q α (Rm P α (phi ε P Q α t)) (Sm Q α (phi ε P Q α t))
      = ENNReal.ofReal (GG P Q α (phi ε P Q α t)) ∧
    0 ≤ GG P Q α (phi ε P Q α t) := by
  have hm : Measurable (phi ε P Q α t) := measurable_phi ε P Q α t
  have hb := abs_phi ε hε P Q α hα t
  have := Rm_prob P α (cc ε α) hα _ hm hb
  have := Sm_prob Q α (cc ε α) hα _ hm hb
  have hR := Rm_kl_ne_top P α (cc ε α) hα _ hm hb
  have hS := Sm_kl_ne_top Q α (cc ε α) hα _ hm hb
  have hid := identity P Q α (cc ε α) hα _ hm hb _ _ hR hS
  rw [klDiv_self, klDiv_self, ← tv_saturate ε hε P Q α t hα ht] at hid
  simp only [ENNReal.toReal_zero, mul_zero, add_zero, sub_self] at hid
  rw [two_cc] at hid
  refine ⟨?_, ?_⟩
  · rw [klTvObj_eq ε hε.le P Q _ _ α (Set.Ioo_subset_Icc_self hα) hR hS, hid]
  · rw [← hid]
    have h1 : 0 ≤ 1 - α := by linarith [hα.2]
    exact add_nonneg (add_nonneg (mul_nonneg hα.1.le ENNReal.toReal_nonneg)
      (mul_nonneg h1 ENNReal.toReal_nonneg))
      (mul_nonneg (mul_nonneg (alphaTilde_nonneg α (Set.Ioo_subset_Icc_self hα)) hε.le)
        (tv_nonneg _ _))

lemma inf_at_sol (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : IsSol ε P Q α t) :
    klTvInf ε P Q α = ENNReal.ofReal (GG P Q α (phi ε P Q α t)) := by
  have hm : Measurable (phi ε P Q α t) := measurable_phi ε P Q α t
  have hb := abs_phi ε hε P Q α hα t
  have := Rm_prob P α (cc ε α) hα _ hm hb
  have := Sm_prob Q α (cc ε α) hα _ hm hb
  refine le_antisymm ?_ (weak_inf ε hε P Q α hα _ hm hb)
  rw [← (primal_at_sol ε hε P Q α t hα ht).1]
  exact klTvInf_le ε P Q α _ _ inferInstance inferInstance

/-- complementary slackness: a dual maximizer against any primal minimizer -/
lemma slack (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (φ : X → ℝ)
    (hφ : Measurable φ) (hb : ∀ x, |φ x| ≤ cc ε α) (hG0 : 0 ≤ GG P Q α φ)
    (hG : klTvInf ε P Q α = ENNReal.ofReal (GG P Q α φ))
    (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hmin : klTvObj ε P Q α R S = klTvInf ε P Q α) :
    R = Rm P α φ ∧ S = Sm Q α φ ∧
      2 * cc ε α * tvDist R S - ((∫ x, φ x ∂(R)) - ∫ x, φ x ∂S) = 0 := by
  have hne : klTvObj ε P Q α R S ≠ ⊤ := by rw [hmin, hG]; exact ENNReal.ofReal_ne_top
  obtain ⟨hR, hS⟩ := kl_ne_top_of_obj ε P Q R S α hα hne
  have hval : α * (klDiv R P).toReal + (1 - α) * (klDiv S Q).toReal
      + 2 * cc ε α * tvDist R S = GG P Q α φ := by
    have := klTvObj_toReal ε hε.le P Q R S α (Set.Ioo_subset_Icc_self hα) hR hS
    rw [hmin, hG, ENNReal.toReal_ofReal hG0] at this
    rw [two_cc]; exact this.symm
  have hid := identity P Q α (cc ε α) hα φ hφ hb R S hR hS
  have hg := tv_gap R S (R + S) (Measure.AbsolutelyContinuous.rfl.add_right S)
    (by rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right R) (cc ε α) φ hφ hb
  have hg0 := integral_nonneg_of_ae (μ := R + S) (ae_of_all _ hg.2.1)
  rw [← hg.2.2] at hg0
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have h1 : 0 ≤ α * (klDiv R (Rm P α φ)).toReal := mul_nonneg hα.1.le ENNReal.toReal_nonneg
  have h2 : 0 ≤ (1 - α) * (klDiv S (Sm Q α φ)).toReal := mul_nonneg h1α.le ENNReal.toReal_nonneg
  have z1 : α * (klDiv R (Rm P α φ)).toReal = 0 := by linarith
  have z2 : (1 - α) * (klDiv S (Sm Q α φ)).toReal = 0 := by linarith
  have z3 : 2 * cc ε α * tvDist R S - ((∫ x, φ x ∂(R)) - ∫ x, φ x ∂S) = 0 := by linarith
  have := Rm_prob P α (cc ε α) hα _ hφ hb
  have := Sm_prob Q α (cc ε α) hα _ hφ hb
  have t1 := (gibbs R P _ (hφ.neg.div_const α) (cc ε α / α)
    (abs_neg_div α _ hα.1 φ hb) hR).1
  have t2 := (gibbs S Q _ (hφ.div_const (1 - α)) (cc ε α / (1 - α))
    (abs_pos_div (1 - α) _ h1α φ hb) hS).1
  have k1 : klDiv R (Rm P α φ) = 0 := by
    have := (mul_eq_zero.1 z1).resolve_left hα.1.ne'
    exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right t1
  have k2 : klDiv S (Sm Q α φ) = 0 := by
    have := (mul_eq_zero.1 z2).resolve_left h1α.ne'
    exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right t2
  exact ⟨klDiv_eq_zero_iff.1 k1, klDiv_eq_zero_iff.1 k2, z3⟩

/-- uniqueness of the primal minimizer -/
lemma min_unique (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α t : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ht : IsSol ε P Q α t)
    (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hmin : klTvObj ε P Q α R S = klTvInf ε P Q α) :
    R = Rm P α (phi ε P Q α t) ∧ S = Sm Q α (phi ε P Q α t) := by
  have h := slack ε hε P Q α hα _ (measurable_phi ε P Q α t) (abs_phi ε hε P Q α hα t)
    (primal_at_sol ε hε P Q α t hα ht).2 (inf_at_sol ε hε P Q α t hα ht) R S hmin
  exact ⟨h.1, h.2.1⟩

/-! ### one-sided balancing at a maximizer -/

noncomputable def aF (ε : ℝ) (P Q : Measure X) (α t : ℝ) : ℝ :=
  (klDiv (Rm P α (phi ε P Q α t)) P).toReal
noncomputable def bF (ε : ℝ) (P Q : Measure X) (α t : ℝ) : ℝ :=
  (klDiv (Sm Q α (phi ε P Q α t)) Q).toReal
noncomputable def wF (ε : ℝ) (P Q : Measure X) (α t : ℝ) : ℝ :=
  tvDist (Rm P α (phi ε P Q α t)) (Sm Q α (phi ε P Q α t))

lemma kl_tilted_formula (P : Measure X) [IsProbabilityMeasure P] (g : X → ℝ) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, |g x| ≤ M) :
    (klDiv (P.tilted g) P).toReal
      = (∫ x, Real.exp (g x) * g x ∂P) / (∫ x, Real.exp (g x) ∂P)
        - Real.log (∫ x, Real.exp (g x) ∂P) := by
  have hexp := integrable_exp_bdd P g hg M hM
  have : IsProbabilityMeasure (P.tilted g) := isProbabilityMeasure_tilted hexp
  have h := (gibbs (P.tilted g) P g hg M hM (klDiv_tilted_ne_top P g hg M hM)).2
  rw [klDiv_self, ENNReal.toReal_zero, zero_add] at h
  rw [h, integral_tilted]
  congr 1
  rw [← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]; ring

lemma integral_tilted_formula (P : Measure X) (g h : X → ℝ) :
    ∫ x, h x ∂(P.tilted g)
      = (∫ x, Real.exp (g x) * h x ∂P) / (∫ x, Real.exp (g x) ∂P) := by
  rw [integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]; ring

lemma tendsto_abF (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α t : ℕ → ℝ) (α₀ t₀ : ℝ) (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1)
    (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1) (h1 : Tendsto α atTop (𝓝 α₀)) (h2 : Tendsto t atTop (𝓝 t₀))
    (hs : ∀ n, IsSol ε P Q (α n) (t n)) (hs₀ : IsSol ε P Q α₀ t₀) :
    Tendsto (fun n => aF ε P Q (α n) (t n)) atTop (𝓝 (aF ε P Q α₀ t₀)) ∧
    Tendsto (fun n => bF ε P Q (α n) (t n)) atTop (𝓝 (bF ε P Q α₀ t₀)) ∧
    Tendsto (fun n => wF ε P Q (α n) (t n)) atTop (𝓝 (wF ε P Q α₀ t₀)) := by
  have h10 : 1 - α₀ ≠ 0 := by have := hα₀.2; intro h; linarith
  have hA := tendsto_At ε hε P Q α t α₀ t₀ hα hα₀ h1 h2
  have hB := tendsto_Bt ε hε P Q α t α₀ t₀ hα hα₀ h1 h2
  have hA0 := (At_pos ε hε P Q α₀ t₀ hα₀).ne'
  have hB0 := (Bt_pos ε hε P Q α₀ t₀ hα₀).ne'
  have ha : ∀ α' t', α' ∈ Set.Ioo (0 : ℝ) 1 → aF ε P Q α' t'
      = (∫ x, Real.exp (-phi ε P Q α' t' x / α') * (-phi ε P Q α' t' x / α') ∂P) / At ε P Q α' t'
        - Real.log (At ε P Q α' t') := fun α' t' h =>
    kl_tilted_formula P _ ((measurable_phi ε P Q α' t').neg.div_const _) (ε / 2)
      (abs_expA ε hε P Q α' t' h)
  have hb : ∀ α' t', α' ∈ Set.Ioo (0 : ℝ) 1 → bF ε P Q α' t'
      = (∫ x, Real.exp (phi ε P Q α' t' x / (1 - α')) * (phi ε P Q α' t' x / (1 - α')) ∂Q)
          / Bt ε P Q α' t' - Real.log (Bt ε P Q α' t') := fun α' t' h =>
    kl_tilted_formula Q _ ((measurable_phi ε P Q α' t').div_const _) (ε / 2)
      (abs_expB ε hε P Q α' t' h)
  have hbound : ∀ y : ℝ, |y| ≤ ε / 2 → |Real.exp y * y| ≤ Real.exp (ε / 2) * (ε / 2) := by
    intro y hy
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.2 (le_of_abs_le hy)) hy (abs_nonneg _) (Real.exp_pos _).le
  have haT : Tendsto (fun n => aF ε P Q (α n) (t n)) atTop (𝓝 (aF ε P Q α₀ t₀)) := by
    simp only [ha _ _ (hα _), ha α₀ t₀ hα₀]
    refine Tendsto.sub (Tendsto.div ?_ hA hA0) (hA.log hA0)
    refine tendsto_int ε hε P Q P α t α₀ t₀ hα hα₀ h1 h2
      (fun n x => Real.exp (-phi ε P Q (α n) (t n) x / α n) * (-phi ε P Q (α n) (t n) x / α n)) _
      (fun n => (Real.measurable_exp.comp ((measurable_phi ε P Q _ _).neg.div_const _)).mul
        ((measurable_phi ε P Q _ _).neg.div_const _)) _
      (fun n x => hbound _ (abs_expA ε hε P Q _ _ (hα n) x)) (fun x hx => ?_)
    have hy := hx.neg.div h1 hα₀.1.ne'
    exact ((Real.continuous_exp.tendsto _).comp hy).mul hy
  have hbT : Tendsto (fun n => bF ε P Q (α n) (t n)) atTop (𝓝 (bF ε P Q α₀ t₀)) := by
    simp only [hb _ _ (hα _), hb α₀ t₀ hα₀]
    refine Tendsto.sub (Tendsto.div ?_ hB hB0) (hB.log hB0)
    refine tendsto_int ε hε P Q Q α t α₀ t₀ hα hα₀ h1 h2
      (fun n x => Real.exp (phi ε P Q (α n) (t n) x / (1 - α n))
        * (phi ε P Q (α n) (t n) x / (1 - α n))) _
      (fun n => (Real.measurable_exp.comp ((measurable_phi ε P Q _ _).div_const _)).mul
        ((measurable_phi ε P Q _ _).div_const _)) _
      (fun n x => hbound _ (abs_expB ε hε P Q _ _ (hα n) x)) (fun x hx => ?_)
    have hy := hx.div (tendsto_const_nhds.sub h1) h10
    exact ((Real.continuous_exp.tendsto _).comp hy).mul hy
  refine ⟨haT, hbT, ?_⟩
  -- TV through the saturation identity
  have hw : ∀ α' t', α' ∈ Set.Ioo (0 : ℝ) 1 → IsSol ε P Q α' t' → wF ε P Q α' t'
      = ((∫ x, Real.exp (-phi ε P Q α' t' x / α') * phi ε P Q α' t' x ∂P) / At ε P Q α' t'
          - (∫ x, Real.exp (phi ε P Q α' t' x / (1 - α')) * phi ε P Q α' t' x ∂Q) / Bt ε P Q α' t')
          / (2 * cc ε α') := by
    intro α' t' h hsol
    have hs := tv_saturate ε hε P Q α' t' h hsol
    unfold Rm Sm at hs
    rw [integral_tilted_formula, integral_tilted_formula] at hs
    have hc := cc_pos ε α' hε h
    rw [eq_div_iff (by positivity), mul_comm]
    exact hs
  have hc : Tendsto (fun n => 2 * cc ε (α n)) atTop (𝓝 (2 * cc ε α₀)) := by
    unfold cc alphaTilde
    exact (((h1.min (tendsto_const_nhds.sub h1)).mul_const ε).div_const 2).const_mul 2
  have hc0 : 2 * cc ε α₀ ≠ 0 := by have := cc_pos ε α₀ hε hα₀; positivity
  simp only [hw _ _ (hα _) (hs _), hw α₀ t₀ hα₀ hs₀]
  refine Tendsto.div (Tendsto.sub (Tendsto.div ?_ hA hA0) (Tendsto.div ?_ hB hB0)) hc hc0
  · refine tendsto_int ε hε P Q P α t α₀ t₀ hα hα₀ h1 h2
      (fun n x => Real.exp (-phi ε P Q (α n) (t n) x / α n) * phi ε P Q (α n) (t n) x) _
      (fun n => (Real.measurable_exp.comp ((measurable_phi ε P Q _ _).neg.div_const _)).mul
        (measurable_phi ε P Q _ _)) (Real.exp (ε / 2) * ε) (fun n x => ?_) (fun x hx => ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.2 (le_of_abs_le (abs_expA ε hε P Q _ _ (hα n) x)))
        ((abs_phi ε hε P Q _ (hα n) _ x).trans (cc_le ε _ hε (hα n))) (abs_nonneg _)
        (Real.exp_pos _).le
    · exact ((Real.continuous_exp.tendsto _).comp (hx.neg.div h1 hα₀.1.ne')).mul hx
  · refine tendsto_int ε hε P Q Q α t α₀ t₀ hα hα₀ h1 h2
      (fun n x => Real.exp (phi ε P Q (α n) (t n) x / (1 - α n)) * phi ε P Q (α n) (t n) x) _
      (fun n => (Real.measurable_exp.comp ((measurable_phi ε P Q _ _).div_const _)).mul
        (measurable_phi ε P Q _ _)) (Real.exp (ε / 2) * ε) (fun n x => ?_) (fun x hx => ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.2 (le_of_abs_le (abs_expB ε hε P Q _ _ (hα n) x)))
        ((abs_phi ε hε P Q _ (hα n) _ x).trans (cc_le ε _ hε (hα n))) (abs_nonneg _)
        (Real.exp_pos _).le
    · exact ((Real.continuous_exp.tendsto _).comp
        (hx.div (tendsto_const_nhds.sub h1) h10)).mul hx

/-- along a sequence `α n → α₀` on which `α̃` is affine with slope `s` -/
lemma balance_seq (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α₀ : ℝ) (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ α ∈ Set.Ioo (0 : ℝ) 1, klTvInf ε P Q α ≤ klTvInf ε P Q α₀)
    (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hmin : klTvObj ε P Q α₀ R S = klTvInf ε P Q α₀)
    (s : ℝ) (α : ℕ → ℝ) (hα : ∀ n, α n ∈ Set.Ioo (0 : ℝ) 1) (h1 : Tendsto α atTop (𝓝 α₀))
    (hs : ∀ n, alphaTilde (α n) - alphaTilde α₀ = s * (α n - α₀)) :
    ((∀ n, α₀ < α n) →
      (klDiv R P).toReal - (klDiv S Q).toReal + s * ε * tvDist R S ≤ 0) ∧
    ((∀ n, α n < α₀) →
      0 ≤ (klDiv R P).toReal - (klDiv S Q).toReal + s * ε * tvDist R S) := by
  choose t ht using fun n => exists_sol ε hε P Q (α n) (hα n)
  obtain ⟨t₀, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := -ε) (b := ε)).tendsto_subseq
    (fun n => sol_bound ε hε P Q (α n) (t n) (hα n) (ht n))
  have h1' : Tendsto (α ∘ φ) atTop (𝓝 α₀) := h1.comp hφ.tendsto_atTop
  have hA := tendsto_At ε hε P Q (α ∘ φ) (t ∘ φ) α₀ t₀ (fun n => hα _) hα₀ h1' hlim
  have hB := tendsto_Bt ε hε P Q (α ∘ φ) (t ∘ φ) α₀ t₀ (fun n => hα _) hα₀ h1' hlim
  have ht₀ : IsSol ε P Q α₀ t₀ := by
    have := (hB.log (Bt_pos ε hε P Q α₀ t₀ hα₀).ne').sub (hA.log (At_pos ε hε P Q α₀ t₀ hα₀).ne')
    exact tendsto_nhds_unique hlim (this.congr fun n => (ht (φ n)).symm)
  obtain ⟨ha, hb, hw⟩ := tendsto_abF ε hε P Q (α ∘ φ) (t ∘ φ) α₀ t₀ (fun n => hα _) hα₀ h1' hlim
    (fun n => ht _) ht₀
  obtain ⟨hRe, hSe⟩ := min_unique ε hε P Q α₀ t₀ hα₀ ht₀ R S hmin
  have ea : (klDiv R P).toReal = aF ε P Q α₀ t₀ := by rw [hRe]; rfl
  have eb : (klDiv S Q).toReal = bF ε P Q α₀ t₀ := by rw [hSe]; rfl
  have ew : tvDist R S = wF ε P Q α₀ t₀ := by rw [hRe, hSe]; rfl
  rw [ea, eb, ew]
  have hD : Tendsto (fun n => aF ε P Q (α (φ n)) (t (φ n)) - bF ε P Q (α (φ n)) (t (φ n))
      + s * ε * wF ε P Q (α (φ n)) (t (φ n))) atTop
      (𝓝 (aF ε P Q α₀ t₀ - bF ε P Q α₀ t₀ + s * ε * wF ε P Q α₀ t₀)) :=
    (ha.sub hb).add (hw.const_mul (s * ε))
  have key : ∀ n, (α n - α₀) * (aF ε P Q (α n) (t n) - bF ε P Q (α n) (t n)
      + s * ε * wF ε P Q (α n) (t n)) ≤ 0 := by
    intro n
    have hm : Measurable (phi ε P Q (α n) (t n)) := measurable_phi ε P Q _ _
    have hbd := abs_phi ε hε P Q (α n) (hα n) (t n)
    have := Rm_prob P (α n) (cc ε (α n)) (hα n) _ hm hbd
    have := Sm_prob Q (α n) (cc ε (α n)) (hα n) _ hm hbd
    have hR := Rm_kl_ne_top P (α n) (cc ε (α n)) (hα n) _ hm hbd
    have hS := Sm_kl_ne_top Q (α n) (cc ε (α n)) (hα n) _ hm hbd
    have e1 := klTvObj_toReal ε hε.le P Q _ _ (α n) (Set.Ioo_subset_Icc_self (hα n)) hR hS
    have e0 := klTvObj_toReal ε hε.le P Q _ _ α₀ (Set.Ioo_subset_Icc_self hα₀) hR hS
    have hv : klTvObj ε P Q (α n) (Rm P (α n) (phi ε P Q (α n) (t n)))
        (Sm Q (α n) (phi ε P Q (α n) (t n))) = klTvInf ε P Q (α n) := by
      rw [inf_at_sol ε hε P Q _ _ (hα n) (ht n)]
      exact (primal_at_sol ε hε P Q _ _ (hα n) (ht n)).1
    have hle : klTvInf ε P Q (α n) ≤ klTvObj ε P Q α₀ (Rm P (α n) (phi ε P Q (α n) (t n)))
        (Sm Q (α n) (phi ε P Q (α n) (t n))) :=
      (hmax _ (hα n)).trans (klTvInf_le ε P Q α₀ _ _ inferInstance inferInstance)
    rw [← hv] at hle
    have hne : klTvObj ε P Q α₀ (Rm P (α n) (phi ε P Q (α n) (t n)))
        (Sm Q (α n) (phi ε P Q (α n) (t n))) ≠ ⊤ := by
      rw [klTvObj_eq ε hε.le P Q _ _ α₀ (Set.Ioo_subset_Icc_self hα₀) hR hS]
      exact ENNReal.ofReal_ne_top
    have := ENNReal.toReal_mono hne hle
    rw [e1, e0] at this
    have hsn : alphaTilde (α n) = alphaTilde α₀ + s * (α n - α₀) := by linarith [hs n]
    rw [hsn] at this
    unfold aF bF wF
    nlinarith [this]
  constructor
  · intro hgt
    refine le_of_tendsto' hD fun n => ?_
    have h2 : 0 < α (φ n) - α₀ := sub_pos.2 (hgt _)
    exact nonpos_of_mul_nonpos_right (key (φ n)) h2
  · intro hlt
    refine ge_of_tendsto' hD fun n => ?_
    have h2 : α (φ n) - α₀ < 0 := sub_neg.2 (hlt _)
    exact nonneg_of_mul_nonpos_right (key (φ n)) h2

/-- the two one-sided conditions at a maximizer -/
lemma balance (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α₀ : ℝ) (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ α ∈ Set.Ioo (0 : ℝ) 1, klTvInf ε P Q α ≤ klTvInf ε P Q α₀)
    (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hmin : klTvObj ε P Q α₀ R S = klTvInf ε P Q α₀) :
    ((α₀ < 1 / 2 → (klDiv R P).toReal - (klDiv S Q).toReal + ε * tvDist R S ≤ 0) ∧
     (1 / 2 ≤ α₀ → (klDiv R P).toReal - (klDiv S Q).toReal - ε * tvDist R S ≤ 0)) ∧
    ((α₀ ≤ 1 / 2 → 0 ≤ (klDiv R P).toReal - (klDiv S Q).toReal + ε * tvDist R S) ∧
     (1 / 2 < α₀ → 0 ≤ (klDiv R P).toReal - (klDiv S Q).toReal - ε * tvDist R S)) := by
  have seq : ∀ d : ℝ, (α₀ + d) ∈ Set.Ioo (0 : ℝ) 1 → ∀ n : ℕ,
      α₀ + d / (n + 1) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro d hd n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hn1 : (1 : ℝ) ≤ n + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rcases le_total 0 d with h | h
    · have h1 : d / (n + 1) ≤ d := div_le_self h hn1
      have h2 : 0 ≤ d / (n + 1) := div_nonneg h hn.le
      exact ⟨by linarith [hα₀.1], by linarith [hd.2]⟩
    · have h1 : d ≤ d / (n + 1) := by
        rw [le_div_iff₀ hn]; nlinarith
      have h2 : d / (n + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hn.le
      exact ⟨by linarith [hd.1], by linarith [hα₀.2]⟩
  have lim : ∀ d : ℝ, Tendsto (fun n : ℕ => α₀ + d / (n + 1)) atTop (𝓝 α₀) := by
    intro d
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul d
    simp only [mul_zero, mul_one_div] at this
    simpa using this.const_add α₀
  have small : ∀ d : ℝ, ∀ n : ℕ, (0 ≤ d → d / (n + 1) ≤ d) ∧ (d ≤ 0 → d ≤ d / (n + 1)) := by
    intro d n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hn1 : (1 : ℝ) ≤ n + 1 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact ⟨fun h => div_le_self h hn1, fun h => by rw [le_div_iff₀ hn]; nlinarith⟩
  have app := fun (s d : ℝ) (hd : (α₀ + d) ∈ Set.Ioo (0 : ℝ) 1)
      (hs : ∀ n : ℕ, alphaTilde (α₀ + d / (n + 1)) - alphaTilde α₀
        = s * ((α₀ + d / (n + 1)) - α₀)) =>
    balance_seq ε hε P Q α₀ hα₀ hmax R S hmin s _ (seq d hd) (lim d) hs
  have low : ∀ a b : ℝ, a ≤ 1 / 2 → b ≤ 1 / 2 → alphaTilde a - alphaTilde b = 1 * (a - b) := by
    intro a b ha hb
    unfold alphaTilde
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]; ring
  have high : ∀ a b : ℝ, 1 / 2 ≤ a → 1 / 2 ≤ b → alphaTilde a - alphaTilde b = -1 * (a - b) := by
    intro a b ha hb
    unfold alphaTilde
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring
  have h0 := hα₀.1
  have h1 := hα₀.2
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · set d := (1 / 2 - α₀) with hd
    have hdp : 0 < d := by linarith
    have := (app 1 d ⟨by linarith, by linarith⟩ (fun n => low _ _ (by
      have := (small d n).1 hdp.le; linarith) h.le)).1 (fun n => by
        have : 0 < d / (n + 1) := div_pos hdp (by positivity)
        linarith)
    linarith
  · set d := (1 - α₀) / 2 with hd
    have hdp : 0 < d := by simp only [hd]; linarith
    have := (app (-1) d ⟨by linarith, by simp only [hd]; linarith⟩ (fun n => high _ _ (by
      have : 0 < d / (n + 1) := div_pos hdp (by positivity)
      linarith) h)).1 (fun n => by
        have : 0 < d / (n + 1) := div_pos hdp (by positivity)
        linarith)
    linarith
  · set d := -(α₀ / 2) with hd
    have hdn : d < 0 := by simp only [hd]; linarith
    have := (app 1 d ⟨by simp only [hd]; linarith, by linarith⟩ (fun n => low _ _ (by
      have : d / (n + 1) < 0 := div_neg_of_neg_of_pos hdn (by positivity)
      linarith) h)).2 (fun n => by
        have : d / (n + 1) < 0 := div_neg_of_neg_of_pos hdn (by positivity)
        linarith)
    linarith
  · set d := (1 / 2 - α₀) with hd
    have hdn : d < 0 := by linarith
    have := (app (-1) d ⟨by linarith, by linarith⟩ (fun n => high _ _ (by
      have := (small d n).2 hdn.le; linarith) h.le)).2 (fun n => by
        have : d / (n + 1) < 0 := div_neg_of_neg_of_pos hdn (by positivity)
        linarith)
    linarith

/-- the weight `τ` -/
lemma exists_tau (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (α₀ : ℝ) (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hmax : ∀ α ∈ Set.Ioo (0 : ℝ) 1, klTvInf ε P Q α ≤ klTvInf ε P Q α₀)
    (R S : Measure X) [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (hmin : klTvObj ε P Q α₀ R S = klTvInf ε P Q α₀) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      (klDiv R P).toReal + τ * ε * tvDist R S
        = (klDiv S Q).toReal + (1 - τ) * ε * tvDist R S ∧
      (α₀ < 1 / 2 → τ = 1) ∧ (1 / 2 < α₀ → τ = 0) := by
  obtain ⟨⟨r1, r2⟩, ⟨l1, l2⟩⟩ := balance ε hε P Q α₀ hα₀ hmax R S hmin
  set a := (klDiv R P).toReal
  set b := (klDiv S Q).toReal
  set W := tvDist R S with hW
  have hW0 : 0 ≤ W := tv_nonneg _ _
  rcases lt_trichotomy α₀ (1 / 2) with h | h | h
  · have e1 := r1 h
    have e2 := l1 h.le
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, by linarith, fun _ => rfl, fun h' => by linarith⟩
  · have e1 := r2 h.ge
    have e2 := l1 h.le
    have n1 : α₀ < 1 / 2 → False := fun h' => by linarith
    have n2 : 1 / 2 < α₀ → False := fun h' => by linarith
    rcases (mul_nonneg hε.le hW0).eq_or_lt with h0 | h0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, fun h' => (n1 h').elim, fun h' => (n2 h').elim⟩
      linarith
    · refine ⟨(b - a + ε * W) / (2 * (ε * W)), ⟨?_, ?_⟩, ?_, fun h' => (n1 h').elim,
        fun h' => (n2 h').elim⟩
      · exact div_nonneg (by linarith) (by linarith)
      · rw [div_le_one (by linarith)]; linarith
      · have hε' := hε.ne'
        have hW' : W ≠ 0 := fun h => by rw [h, mul_zero] at h0; exact lt_irrefl _ h0
        field_simp
        ring
  · have e1 := r2 h.le
    have e2 := l2 h
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith, fun h' => by linarith, fun _ => rfl⟩

/-- turn the real balancing equation into the `ℝ≥0∞` one -/
lemma ofReal_balance (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (τ ε W : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) (hW : 0 ≤ W) (h : a.toReal + τ * ε * W = b.toReal + (1 - τ) * ε * W) :
    a + ENNReal.ofReal (τ * ε * W) = b + ENNReal.ofReal ((1 - τ) * ε * W) := by
  have h1 : 0 ≤ τ * ε * W := mul_nonneg (mul_nonneg hτ.1 hε) hW
  have h2 : 0 ≤ (1 - τ) * ε * W := mul_nonneg (mul_nonneg (by linarith [hτ.2]) hε) hW
  conv_lhs => rw [← ENNReal.ofReal_toReal ha]
  conv_rhs => rw [← ENNReal.ofReal_toReal hb]
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg h1, ← ENNReal.ofReal_add ENNReal.toReal_nonneg h2, h]

end PrivBayesTest.Dev.Dual
end

section
set_option autoImplicit false

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace PrivBayesTest.Dev.DualC2

open PrivBayesTest.Dev.Dual FoundationsRL.DECLower

variable {X : Type*} [MeasurableSpace X]

/-- Donsker–Varadhan inequalities on simple functions -/
def DV (P R : Measure X) (M : ℝ) : Prop :=
  ∀ g : SimpleFunc X ℝ, (∫ x, g x ∂(R)) - Real.log (∫ x, Real.exp (g x) ∂P) ≤ M

lemma simple_bound (g : SimpleFunc X ℝ) : ∃ C : ℝ, ∀ x, |g x| ≤ C := by
  obtain ⟨C, hC⟩ := g.exists_forall_norm_le
  exact ⟨C, fun x => by rw [← Real.norm_eq_abs]; exact hC x⟩

lemma dv_of_kl (P R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure R] (M : ℝ)
    (hM : 0 ≤ M) (h : klDiv R P ≤ ENNReal.ofReal M) : DV P R M := by
  intro g
  have hne : klDiv R P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨C, hC⟩ := simple_bound g
  have := (gibbs R P g g.measurable C hC hne).2
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hM] at h2
  have : 0 ≤ (klDiv R (P.tilted g)).toReal := ENNReal.toReal_nonneg
  linarith

lemma dv_bounded (P R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure R] (M : ℝ)
    (h : DV P R M) (g : X → ℝ) (hg : Measurable g) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x, |g x| ≤ C) :
    (∫ x, g x ∂(R)) - Real.log (∫ x, Real.exp (g x) ∂P) ≤ M := by
  have hs := hg.stronglyMeasurable
  set u : ℕ → SimpleFunc X ℝ := fun n => hs.approxBounded C n with hu
  have hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (g x)) := fun x =>
    hs.tendsto_approxBounded_of_norm_le (by rw [Real.norm_eq_abs]; exact hC x)
  have hbd : ∀ n x, |u n x| ≤ C := fun n x => by
    rw [← Real.norm_eq_abs]; exact hs.norm_approxBounded_le hC0 n x
  have h1 : Tendsto (fun n => ∫ x, u n x ∂(R)) atTop (𝓝 (∫ x, g x ∂(R))) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (u n).measurable.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbd n x) (ae_of_all _ hlim)
  have h2 : Tendsto (fun n => ∫ x, Real.exp (u n x) ∂P) atTop (𝓝 (∫ x, Real.exp (g x) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => Real.exp C)
      (fun n => (Real.measurable_exp.comp (u n).measurable).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_of_abs_le (hbd n x)))
      (ae_of_all _ fun x => (Real.continuous_exp.tendsto _).comp (hlim x))
  have hpos : 0 < ∫ x, Real.exp (g x) ∂P := integral_exp_pos (integrable_exp_bdd P g hg C hC)
  exact le_of_tendsto' (h1.sub (h2.log hpos.ne')) fun n => h (u n)

/-- uniform absolute continuity from the inequalities for `lam · 1_A` -/
lemma small_of_ineq (P : Measure X) [IsProbabilityMeasure P] (M : ℝ) (hM : 0 ≤ M) (δ : ℝ)
    (hδ : 0 < δ) : ∃ lam η : ℝ, 0 < lam ∧ 0 < η ∧ ∀ r p : ℝ, 0 ≤ p → p < η →
      lam * r - Real.log (1 + (Real.exp lam - 1) * p) ≤ M → r < δ := by
  set lam := 2 * (M + 1) / δ with hlam
  have hl : 0 < lam := by positivity
  have he : 0 < Real.exp lam - 1 := by
    have := Real.one_lt_exp_iff.2 hl; linarith
  refine ⟨lam, 1 / (Real.exp lam - 1), hl, by positivity, fun r p hp hpη h => ?_⟩
  have h1 : (Real.exp lam - 1) * p < 1 := by
    rw [lt_div_iff₀ he] at hpη; linarith
  have h2 : 0 ≤ (Real.exp lam - 1) * p := mul_nonneg he.le hp
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + (Real.exp lam - 1) * p by linarith)
  have h4 : lam * r < lam * δ := by
    have : lam * δ = 2 * (M + 1) := by rw [hlam]; field_simp
    linarith
  exact lt_of_mul_lt_mul_left h4 hl.le

noncomputable def ind (lam : ℝ) (A : Set X) (hA : MeasurableSet A) : SimpleFunc X ℝ :=
  SimpleFunc.piecewise A hA (SimpleFunc.const X lam) (SimpleFunc.const X 0)

lemma ind_apply (lam : ℝ) (A : Set X) (hA : MeasurableSet A) (x : X) :
    ind lam A hA x = A.indicator (fun _ => lam) x := by
  classical
  unfold ind
  rw [SimpleFunc.coe_piecewise]
  by_cases h : x ∈ A <;> simp [h]

lemma int_exp_ind (P : Measure X) [IsProbabilityMeasure P] (lam : ℝ) (A : Set X)
    (hA : MeasurableSet A) :
    ∫ x, Real.exp (ind lam A hA x) ∂P = 1 + (Real.exp lam - 1) * (P A).toReal := by
  have e : (fun x => Real.exp (ind lam A hA x))
      = fun x => 1 + A.indicator (fun _ => Real.exp lam - 1) x := by
    funext x
    rw [ind_apply]
    by_cases h : x ∈ A <;> simp [h]
  rw [e, integral_add (integrable_const _) ((integrable_const _).indicator hA),
    integral_indicator_const _ hA]
  simp [measureReal_def, mul_comm]

lemma kl_of_dv (P R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure R] (M : ℝ)
    (hM : 0 ≤ M) (h : DV P R M) : klDiv R P ≤ ENNReal.ofReal M := by
  have hac : R ≪ P := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    by_contra hne
    have hpos : 0 < (R A).toReal := ENNReal.toReal_pos hne (measure_ne_top _ _)
    obtain ⟨lam, η, hl, hη, key⟩ := small_of_ineq P M hM _ hpos
    refine lt_irrefl (R A).toReal (key _ 0 le_rfl hη ?_)
    have := h (ind lam A hA)
    rw [int_exp_ind, h0, ENNReal.toReal_zero] at this
    have e : ∫ x, ind lam A hA x ∂(R) = lam * (R A).toReal := by
      simp only [ind_apply]
      rw [integral_indicator_const _ hA]
      simp [measureReal_def, mul_comm]
    rwa [e] at this
  set f : X → ℝ := fun x => (R.rnDeriv P x).toReal with hf
  have hfm : Measurable f := (Measure.measurable_rnDeriv R P).ennreal_toReal
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hfi : Integrable f P := Measure.integrable_toReal_rnDeriv
  have hf1 : ∫ x, f x ∂P = 1 := by
    rw [hf, Measure.integral_toReal_rnDeriv hac]; simp
  set g : ℕ → X → ℝ := fun n x =>
    if f x = 0 then -(n : ℝ) else max (-(n : ℝ)) (min (n : ℝ) (Real.log (f x))) with hg
  have hn0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have hgm : ∀ n, Measurable (g n) := fun n =>
    Measurable.ite (hfm (measurableSet_singleton 0)) measurable_const
      (measurable_const.max (measurable_const.min (Real.measurable_log.comp hfm)))
  have hgb : ∀ n x, |g n x| ≤ n := by
    intro n x
    simp only [hg]
    split_ifs
    · rw [abs_neg, abs_of_nonneg (hn0 n)]
    · rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [hn0 n]) (min_le_left _ _)⟩
  have hexp : ∀ n x, Real.exp (g n x) ≤ f x + Real.exp (-(n : ℝ)) := by
    intro n x
    simp only [hg]
    split_ifs with h0
    · rw [h0, zero_add]
    · have hp : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm h0)
      rcases le_total (min (n : ℝ) (Real.log (f x))) (-(n : ℝ)) with h' | h'
      · rw [max_eq_left h']; linarith
      · rw [max_eq_right h']
        have := Real.exp_le_exp.2 (min_le_right (n : ℝ) (Real.log (f x)))
        rw [Real.exp_log hp] at this
        linarith [Real.exp_pos (-(n : ℝ))]
  have hlow : ∀ n x, 0 ≤ f x * g n x + 1 := by
    intro n x
    by_cases h0 : f x = 0
    · rw [h0]; simp
    have hp : 0 < f x := lt_of_le_of_ne (hf0 x) (Ne.symm h0)
    have hmin : min (n : ℝ) (Real.log (f x)) ≤ g n x := by
      simp only [hg, if_neg h0]; exact le_max_right _ _
    rcases le_total 1 (f x) with h1 | h1
    · have : 0 ≤ g n x := (le_min (hn0 n) (Real.log_nonneg h1)).trans hmin
      have := mul_nonneg (hf0 x) this
      linarith
    · have hl : Real.log (f x) ≤ 0 := Real.log_nonpos (hf0 x) h1
      rw [min_eq_right (hl.trans (hn0 n))] at hmin
      have h2 := Real.one_sub_inv_le_log_of_pos hp
      have h3 := mul_le_mul_of_nonneg_left (h2.trans hmin) (hf0 x)
      have : f x * (1 - (f x)⁻¹) = f x - 1 := by field_simp
      linarith
  have hlim : ∀ x, Tendsto (fun n => f x * g n x + 1) atTop (𝓝 (f x * Real.log (f x) + 1)) := by
    intro x
    refine Tendsto.add_const 1 ?_
    by_cases h0 : f x = 0
    · simp [h0]
    refine Tendsto.const_mul _ (tendsto_const_nhds.congr' ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |Real.log (f x)|] with n hn
    have h1 := abs_le.1 hn
    simp only [hg, if_neg h0]
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hint : ∀ n, Integrable (fun x => f x * g n x) P := fun n =>
    hfi.mul_bdd (hgm n).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hgb n x)
  have hbound : ∀ n : ℕ, ∫ x, (f x * g n x + 1) ∂P ≤ M + 1 + Real.exp (-(n : ℝ)) := by
    intro n
    have h1 := dv_bounded P R M h (g n) (hgm n) n (hn0 n) (hgb n)
    have h2 : ∫ x, g n x ∂(R) = ∫ x, f x * g n x ∂P := by
      rw [← integral_rnDeriv_smul hac]
      rfl
    have hei := integrable_exp_bdd P (g n) (hgm n) n (hgb n)
    have h3 : ∫ x, Real.exp (g n x) ∂P ≤ 1 + Real.exp (-(n : ℝ)) := by
      have := integral_mono (g := fun x => f x + Real.exp (-(n : ℝ))) hei
        (hfi.add (integrable_const _)) (hexp n)
      rw [integral_add hfi (integrable_const _), hf1] at this
      simpa using this
    have h4 := Real.log_le_sub_one_of_pos (integral_exp_pos hei)
    rw [integral_add (hint n) (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith
  have hFm : Measurable (fun x => f x * Real.log (f x) + 1) :=
    (hfm.mul (Real.measurable_log.comp hfm)).add_const 1
  have hF0 : ∀ x, 0 ≤ f x * Real.log (f x) + 1 := fun x =>
    ge_of_tendsto' (hlim x) fun n => hlow n x
  have hfatou : ∫⁻ x, ENNReal.ofReal (f x * Real.log (f x) + 1) ∂P ≤ ENNReal.ofReal (M + 1) := by
    have e : ∀ x, ENNReal.ofReal (f x * Real.log (f x) + 1)
        = liminf (fun n => ENNReal.ofReal (f x * g n x + 1)) atTop := fun x =>
      (ENNReal.tendsto_ofReal (hlim x)).liminf_eq.symm
    rw [lintegral_congr e]
    refine (lintegral_liminf_le fun n => ((hfm.mul (hgm n)).add_const 1).ennreal_ofReal).trans ?_
    have hT : Tendsto (fun n : ℕ => ENNReal.ofReal (M + 1 + Real.exp (-(n : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal (M + 1))) := by
      refine ENNReal.tendsto_ofReal ?_
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_add (M + 1)
      simpa using this
    rw [← hT.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
    have h1 : Integrable (fun x => f x * g n x + 1) P := (hint n).add (integrable_const 1)
    have h2 := ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ (hlow n))
    exact le_trans (le_of_eq h2.symm) (ENNReal.ofReal_le_ofReal (hbound n))
  have hFi : Integrable (fun x => f x * Real.log (f x) + 1) P :=
    (lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable (ae_of_all _ hF0)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  have hFv : ∫ x, (f x * Real.log (f x) + 1) ∂P ≤ M + 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF0)] at hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hfatou
  have hflog : Integrable (fun x => f x * Real.log (f x)) P :=
    (hFi.sub (integrable_const 1)).congr (ae_of_all _ fun x => by simp)
  have hllr : Integrable (llr R P) R := (integrable_rnDeriv_mul_log_iff hac).1 hflog
  have hv : ∫ x, llr R P x ∂(R) ≤ M := by
    rw [← integral_rnDeriv_mul_log hac]
    change ∫ x, f x * Real.log (f x) ∂P ≤ M
    rw [integral_add hflog (integrable_const _)] at hFv
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hFv
    linarith
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hac hllr)]
  apply ENNReal.ofReal_le_ofReal
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  exact hv

/-! ### compactness -/

noncomputable def tr (a : ℝ≥0∞) : ℝ := (min a 1).toReal

lemma continuous_tr : Continuous tr :=
  ENNReal.continuousOn_toReal.comp_continuous (continuous_id.min continuous_const)
    (fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))

abbrev Idx (X : Type*) [MeasurableSpace X] := {A : Set X // MeasurableSet A}

def fib (g : SimpleFunc X ℝ) (y : ℝ) : Idx X := ⟨g ⁻¹' {y}, g.measurableSet_fiber y⟩

def Tset (P : Measure X) (M : ℝ) : Set (Idx X → ℝ≥0∞) :=
  {m | m ⟨Set.univ, MeasurableSet.univ⟩ = 1 ∧ (∀ A, m A ≤ 1) ∧
    (∀ A B : Idx X, Disjoint A.1 B.1 → m ⟨A.1 ∪ B.1, A.2.union B.2⟩ = m A + m B) ∧
    ∀ g : SimpleFunc X ℝ, (∑ y ∈ g.range, y * tr (m (fib g y)))
      - Real.log (∫ x, Real.exp (g x) ∂P) ≤ M}

lemma isClosed_Tset (P : Measure X) (M : ℝ) : IsClosed (Tset P M) := by
  have c : ∀ A : Idx X, Continuous fun m : Idx X → ℝ≥0∞ => m A := fun A => continuous_apply A
  have h1 : IsClosed {m : Idx X → ℝ≥0∞ | m ⟨Set.univ, MeasurableSet.univ⟩ = 1} :=
    isClosed_eq (c _) continuous_const
  have h2 : IsClosed {m : Idx X → ℝ≥0∞ | ∀ A, m A ≤ 1} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun A => isClosed_le (c A) continuous_const
  have h3 : IsClosed {m : Idx X → ℝ≥0∞ | ∀ A B : Idx X, Disjoint A.1 B.1 →
      m ⟨A.1 ∪ B.1, A.2.union B.2⟩ = m A + m B} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
      isClosed_eq (c _) ((c A).add (c B))
  have h4 : IsClosed {m : Idx X → ℝ≥0∞ | ∀ g : SimpleFunc X ℝ,
      (∑ y ∈ g.range, y * tr (m (fib g y))) - Real.log (∫ x, Real.exp (g x) ∂P) ≤ M} := by
    rw [Set.setOf_forall]
    refine isClosed_iInter fun g => ?_
    have hs : Continuous fun m : Idx X → ℝ≥0∞ => ∑ y ∈ g.range, y * tr (m (fib g y)) :=
      continuous_finset_sum _ fun y _ =>
        continuous_const.mul (continuous_tr.comp (c (fib g y)))
    exact isClosed_le (hs.sub continuous_const) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

lemma sum_eq_integral (R : Measure X) [IsProbabilityMeasure R] (g : SimpleFunc X ℝ) :
    (∑ y ∈ g.range, y * tr (R (g ⁻¹' {y}))) = ∫ x, g x ∂(R) := by
  rw [SimpleFunc.integral_eq_sum g (SimpleFunc.integrable_of_isFiniteMeasure g)]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold tr
  rw [min_eq_left prob_le_one, smul_eq_mul, mul_comm, measureReal_def]

lemma image_eq (P : Measure X) [IsProbabilityMeasure P] (M : ℝ) (hM : 0 ≤ M) :
    (fun R : ProbabilityMeasure X => fun A : Idx X => (R : Measure X) A.1) ''
      {R | klDiv (R : Measure X) P ≤ ENNReal.ofReal M} = Tset P M := by
  ext m
  constructor
  · rintro ⟨R, hR, rfl⟩
    refine ⟨by simp, fun A => prob_le_one, fun A B hd => measure_union hd B.2, fun g => ?_⟩
    have := dv_of_kl P (R : Measure X) M hM hR g
    rw [← sum_eq_integral (R : Measure X) g] at this
    exact this
  · rintro ⟨hu, h1, hadd, hdv⟩
    have hempty : m ⟨∅, MeasurableSet.empty⟩ = 0 := by
      have h := hadd ⟨∅, MeasurableSet.empty⟩ ⟨∅, MeasurableSet.empty⟩ (Set.empty_disjoint _)
      simp only [Set.union_self] at h
      have hne : m ⟨∅, MeasurableSet.empty⟩ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 _)
      exact (ENNReal.add_right_inj hne).1 (by rw [add_zero]; exact h.symm)
    have hsmall : ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ A : Idx X, (P A.1).toReal < η →
        tr (m A) < δ := by
      intro δ hδ
      obtain ⟨lam, η, hl, hη, key⟩ := small_of_ineq P M hM δ hδ
      refine ⟨η, hη, fun A hA => key _ _ ENNReal.toReal_nonneg hA ?_⟩
      have h := hdv (ind lam A.1 A.2)
      rw [int_exp_ind] at h
      have hfib : (ind lam A.1 A.2) ⁻¹' {lam} = A.1 := by
        ext x
        rw [Set.mem_preimage, Set.mem_singleton_iff, ind_apply]
        by_cases hx : x ∈ A.1
        · simp [hx]
        · simp [hx, hl.ne]
      have hsum : (∑ y ∈ (ind lam A.1 A.2).range, y * tr (m (fib (ind lam A.1 A.2) y)))
          = lam * tr (m A) := by
        have e : fib (ind lam A.1 A.2) lam = A := Subtype.ext hfib
        rw [Finset.sum_eq_single lam]
        · rw [e]
        · intro y hy hne
          obtain ⟨x, hx⟩ := SimpleFunc.mem_range.1 hy
          rw [ind_apply] at hx
          by_cases hxA : x ∈ A.1
          · rw [Set.indicator_of_mem hxA] at hx
            exact absurd hx.symm hne
          · rw [Set.indicator_of_notMem hxA] at hx
            rw [← hx, zero_mul]
        · intro hnot
          have hA0 : A = ⟨∅, MeasurableSet.empty⟩ := by
            refine Subtype.ext (Set.eq_empty_iff_forall_notMem.2 fun x hx => hnot ?_)
            refine SimpleFunc.mem_range.2 ⟨x, ?_⟩
            rw [ind_apply, Set.indicator_of_mem hx]
          rw [e, hA0, hempty]
          simp [tr]
      rwa [hsum] at h
    have htr : ∀ A : Idx X, tr (m A) = (m A).toReal := fun A => by
      unfold tr; rw [min_eq_left (h1 A)]
    have hne : ∀ A : Idx X, m A ≠ ⊤ := fun A => ne_top_of_le_ne_top ENNReal.one_ne_top (h1 A)
    have hmU : ∀ ⦃F : ℕ → Set X⦄ (hF : ∀ i, MeasurableSet (F i)),
        Pairwise (Function.onFun Disjoint F) →
        m ⟨⋃ i, F i, MeasurableSet.iUnion hF⟩ = ∑' i, m ⟨F i, hF i⟩ := by
      intro F hF hd
      set U : Idx X := ⟨⋃ i, F i, MeasurableSet.iUnion hF⟩ with hU
      have hS : ∀ n, MeasurableSet (⋃ i ∈ Finset.range n, F i) := fun n =>
        Finset.measurableSet_biUnion _ fun i _ => hF i
      have hfin : ∀ n, m ⟨⋃ i ∈ Finset.range n, F i, hS n⟩
          = ∑ i ∈ Finset.range n, m ⟨F i, hF i⟩ := by
        intro n
        induction n with
        | zero =>
          have e : (⟨⋃ i ∈ Finset.range 0, F i, hS 0⟩ : Idx X) = ⟨∅, MeasurableSet.empty⟩ :=
            Subtype.ext (by simp)
          rw [e, hempty]; simp
        | succ n ih =>
          have hdn : Disjoint (⋃ i ∈ Finset.range n, F i) (F n) := by
            rw [Set.disjoint_iUnion₂_left]
            intro i hi
            exact hd (Finset.mem_range.1 hi).ne
          have h := hadd ⟨_, hS n⟩ ⟨F n, hF n⟩ hdn
          have e : (⟨⋃ i ∈ Finset.range (n + 1), F i, hS (n + 1)⟩ : Idx X)
              = ⟨(⋃ i ∈ Finset.range n, F i) ∪ F n, (hS n).union (hF n)⟩ := by
            refine Subtype.ext ?_
            change (⋃ i ∈ Finset.range (n + 1), F i) = (⋃ i ∈ Finset.range n, F i) ∪ F n
            rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
          rw [e, h, ih, Finset.sum_range_succ]
      set D : ℕ → Set X := fun n => U.1 \ ⋃ i ∈ Finset.range n, F i with hD
      have hDm : ∀ n, MeasurableSet (D n) := fun n => U.2.diff (hS n)
      have hsplit : ∀ n, m U = (∑ i ∈ Finset.range n, m ⟨F i, hF i⟩) + m ⟨D n, hDm n⟩ := by
        intro n
        have h := hadd ⟨_, hS n⟩ ⟨D n, hDm n⟩ Set.disjoint_sdiff_right
        have e : (⟨(⋃ i ∈ Finset.range n, F i) ∪ D n, (hS n).union (hDm n)⟩ : Idx X) = U := by
          refine Subtype.ext (Set.union_diff_cancel ?_)
          exact Set.iUnion₂_subset fun i _ => Set.subset_iUnion F i
        rw [e, hfin] at h
        exact h
      have hDa : Antitone D := fun a b hab => Set.sdiff_subset_sdiff_right
        (Set.biUnion_subset_biUnion_left (fun i hi =>
          Finset.mem_range.2 (lt_of_lt_of_le (Finset.mem_range.1 hi) hab)))
      have hDi : ⋂ n, D n = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
        rw [Set.mem_iInter] at hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hx 0).1
        exact (hx (i + 1)).2 (Set.mem_biUnion (Finset.self_mem_range_succ i) hi)
      have hPD : Tendsto (fun n => (P (D n)).toReal) atTop (𝓝 0) := by
        have := tendsto_measure_iInter_atTop (μ := P) (fun n => (hDm n).nullMeasurableSet) hDa
          ⟨0, measure_ne_top _ _⟩
        rw [hDi, measure_empty] at this
        exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
      have hmD : Tendsto (fun n => m ⟨D n, hDm n⟩) atTop (𝓝 0) := by
        rw [← ENNReal.tendsto_toReal_iff (fun n => hne _) ENNReal.zero_ne_top, ENNReal.toReal_zero]
        rw [Metric.tendsto_nhds]
        intro δ hδ
        obtain ⟨η, hη, key⟩ := hsmall δ hδ
        filter_upwards [hPD.eventually_lt_const hη] with n hn
        have := key ⟨D n, hDm n⟩ hn
        rw [htr] at this
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
        exact this
      have hT := (ENNReal.tendsto_nat_tsum fun i => m ⟨F i, hF i⟩).add hmD
      rw [add_zero] at hT
      exact tendsto_nhds_unique (tendsto_const_nhds.congr hsplit) hT
    set μ : Measure X := Measure.ofMeasurable (fun A hA => m ⟨A, hA⟩) hempty hmU with hμ
    have happ : ∀ (A : Set X) (hA : MeasurableSet A), μ A = m ⟨A, hA⟩ := fun A hA =>
      Measure.ofMeasurable_apply A hA
    have : IsProbabilityMeasure μ := ⟨by rw [happ _ MeasurableSet.univ, hu]⟩
    refine ⟨⟨μ, this⟩, ?_, ?_⟩
    · change klDiv μ P ≤ ENNReal.ofReal M
      refine kl_of_dv P μ M hM fun g => ?_
      rw [← sum_eq_integral μ g]
      have e : (∑ y ∈ g.range, y * tr (μ (g ⁻¹' {y})))
          = ∑ y ∈ g.range, y * tr (m (fib g y)) :=
        Finset.sum_congr rfl fun y _ => by rw [happ _ (g.measurableSet_fiber y)]; rfl
      rw [e]; exact hdv g
    · funext A
      exact happ A.1 A.2

lemma isCompact_ball (P : Measure X) [IsProbabilityMeasure P] (M : ℝ) (hM : 0 ≤ M) :
    IsCompact ((fun R : ProbabilityMeasure X => fun A : Idx X => (R : Measure X) A.1) ''
      {R | klDiv (R : Measure X) P ≤ ENNReal.ofReal M}) := by
  rw [image_eq P M hM]
  exact (isClosed_Tset P M).isCompact

/-! ### minimizers -/

section
variable (ε : ℝ) (hε : 0 < ε) (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
include hε

lemma obj_PQ (α : ℝ) : klTvObj ε P Q α P Q = ENNReal.ofReal (alphaTilde α * ε * tvDist P Q) := by
  unfold klTvObj
  simp

lemma inf_le_PQ (α : ℝ) :
    klTvInf ε P Q α ≤ ENNReal.ofReal (alphaTilde α * ε * tvDist P Q) := by
  rw [← obj_PQ ε hε P Q α]
  exact klTvInf_le ε P Q α P Q inferInstance inferInstance

lemma mem_K (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (R S : ProbabilityMeasure X)
    (h : klTvObj ε P Q α R S = klTvInf ε P Q α) :
    klDiv (R : Measure X) P ≤ ENNReal.ofReal (ε * tvDist P Q) ∧
      klDiv (S : Measure X) Q ≤ ENNReal.ofReal (ε * tvDist P Q) := by
  have hle := inf_le_PQ ε hε P Q α
  rw [← h] at hle
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨hR, hS⟩ := kl_ne_top_of_obj ε P Q _ _ α hα hne
  have hα' := Set.Ioo_subset_Icc_self hα
  rw [klTvObj_eq ε hε.le P Q _ _ α hα' hR hS] at hle
  have hT : 0 ≤ ε * tvDist P Q := mul_nonneg hε.le (tv_nonneg _ _)
  have hk := alphaTilde_nonneg α hα'
  rw [ENNReal.ofReal_le_ofReal_iff (by rw [mul_assoc]; exact mul_nonneg hk hT)] at hle
  have h1 : 0 ≤ α * (klDiv (R : Measure X) P).toReal := mul_nonneg hα.1.le ENNReal.toReal_nonneg
  have h2 : 0 ≤ (1 - α) * (klDiv (S : Measure X) Q).toReal :=
    mul_nonneg (by linarith [hα.2]) ENNReal.toReal_nonneg
  have h3 : 0 ≤ alphaTilde α * ε * tvDist (R : Measure X) S :=
    mul_nonneg (mul_nonneg hk hε.le) (tv_nonneg _ _)
  have k1 : alphaTilde α * ε * tvDist P Q ≤ α * (ε * tvDist P Q) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) hT
  have k2 : alphaTilde α * ε * tvDist P Q ≤ (1 - α) * (ε * tvDist P Q) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hT
  constructor
  · rw [← ENNReal.ofReal_toReal hR]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_mul_le_mul_left (by linarith) hα.1
  · rw [← ENNReal.ofReal_toReal hS]
    apply ENNReal.ofReal_le_ofReal
    exact le_of_mul_le_mul_left (by linarith) (by linarith [hα.2] : (0 : ℝ) < 1 - α)

lemma exists_min_K (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ R S : ProbabilityMeasure X, klTvObj ε P Q α R S = klTvInf ε P Q α ∧
      klDiv (R : Measure X) P ≤ ENNReal.ofReal (ε * tvDist P Q) ∧
      klDiv (S : Measure X) Q ≤ ENNReal.ofReal (ε * tvDist P Q) := by
  by_cases h : α ∈ Set.Ioo (0 : ℝ) 1
  · obtain ⟨-, hex, -⟩ := proposition_2_3 ε hε P Q
    obtain ⟨R, S, hRS⟩ := hex α h
    exact ⟨R, S, hRS, mem_K ε hε P Q α h R S hRS⟩
  · have h0 : alphaTilde α = 0 := by
      unfold alphaTilde
      rcases hα.1.eq_or_lt with h' | h'
      · rw [← h']; norm_num
      rcases hα.2.eq_or_lt with h'' | h''
      · rw [h'']; norm_num
      exact absurd ⟨h', h''⟩ h
    have hobj : klTvObj ε P Q α P Q = 0 := by
      rw [obj_PQ ε hε P Q α, h0]; simp
    refine ⟨⟨P, inferInstance⟩, ⟨Q, inferInstance⟩, ?_, ?_, ?_⟩
    · change klTvObj ε P Q α P Q = _
      refine le_antisymm (by rw [hobj]; exact zero_le) ?_
      exact klTvInf_le ε P Q α P Q inferInstance inferInstance
    · change klDiv P P ≤ _
      rw [klDiv_self]; exact zero_le
    · change klDiv Q Q ≤ _
      rw [klDiv_self]; exact zero_le

lemma inf_ne_top (α : ℝ) : klTvInf ε P Q α ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (inf_le_PQ ε hε P Q α)

lemma exists_max (hPQ : P ≠ Q) : ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ α ∈ Set.Ioo (0 : ℝ) 1, klTvInf ε P Q α ≤ klTvInf ε P Q α₀ := by
  obtain ⟨⟨hconc, -, -⟩, hex, -⟩ := proposition_2_3 ε hε P Q
  set h : ℝ → ℝ := fun α => (klTvInf ε P Q α).toReal with hh
  have hT0 : 0 ≤ tvDist P Q := tv_nonneg _ _
  have hup : ∀ α ∈ Set.Ioo (0 : ℝ) 1, h α ≤ alphaTilde α * (ε * tvDist P Q) := by
    intro α hα
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (inf_le_PQ ε hε P Q α)
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg
      (alphaTilde_nonneg α (Set.Ioo_subset_Icc_self hα)) hε.le) hT0), mul_assoc] at this
    exact this
  have hc : ConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) h := by
    refine ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := (convex_Ioo (0 : ℝ) 1) hx hy ha hb hab
    obtain ⟨R, S, hRS⟩ := hex _ hz
    have hne : klTvObj ε P Q (a • x + b • y) R S ≠ ⊤ := by
      rw [hRS]; exact inf_ne_top ε hε P Q _
    obtain ⟨hR, hS⟩ := kl_ne_top_of_obj ε P Q _ _ _ hz hne
    have key := (hconc R S inferInstance inferInstance hR hS).2 hx hy ha hb hab
    have hle : ∀ w ∈ Set.Ioo (0 : ℝ) 1, h w ≤ (klTvObj ε P Q w R S).toReal := by
      intro w hw
      refine ENNReal.toReal_mono ?_ (klTvInf_le ε P Q w _ _ inferInstance inferInstance)
      rw [klTvObj_eq ε hε.le P Q _ _ w (Set.Ioo_subset_Icc_self hw) hR hS]
      exact ENNReal.ofReal_ne_top
    simp only [smul_eq_mul] at key hRS hz ⊢
    have e : (klTvObj ε P Q (a * x + b * y) R S).toReal = h (a * x + b * y) := by
      rw [hRS]
    rw [e] at key
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hle x hx) ha)
      (mul_le_mul_of_nonneg_left (hle y hy) hb)) key
  have hcont : ContinuousOn h (Set.Ioo (0 : ℝ) 1) := hc.continuousOn isOpen_Ioo
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hpos : 0 < h (1 / 2) := by
    obtain ⟨R, S, hRS⟩ := hex _ hhalf
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h0 => hPQ ?_
    have h1 : klTvInf ε P Q (1 / 2) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 h0.symm).resolve_right (inf_ne_top ε hε P Q _)
    rw [← hRS] at h1
    unfold klTvObj at h1
    rw [add_eq_zero, add_eq_zero] at h1
    obtain ⟨⟨k1, k2⟩, k3⟩ := h1
    have a1 : ENNReal.ofReal (1 / 2) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero]; norm_num
    have a2 : ENNReal.ofReal (1 - 1 / 2) ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero]; norm_num
    have e1 : (R : Measure X) = P := klDiv_eq_zero_iff.1 ((mul_eq_zero.1 k1).resolve_left a1)
    have e2 : (S : Measure X) = Q := klDiv_eq_zero_iff.1 ((mul_eq_zero.1 k2).resolve_left a2)
    rw [e1, e2, ENNReal.ofReal_eq_zero] at k3
    have hk : 0 < alphaTilde (1 / 2) * ε := by
      have : alphaTilde (1 / 2) = 1 / 2 := by unfold alphaTilde; norm_num
      rw [this]; positivity
    have : tvDist P Q ≤ 0 := by
      by_contra hn
      exact absurd k3 (not_le.2 (mul_pos hk (not_le.1 hn)))
    exact eq_of_tv_zero P Q (le_antisymm this hT0)
  have hhalf_le : h (1 / 2) ≤ 1 / 2 * (ε * tvDist P Q) := by
    have := hup _ hhalf
    have e : alphaTilde (1 / 2) = 1 / 2 := by unfold alphaTilde; norm_num
    rwa [e] at this
  have hK : 0 < ε * tvDist P Q := by linarith
  set δ := h (1 / 2) / (2 * (ε * tvDist P Q)) with hδ
  have hδ0 : 0 < δ := div_pos hpos (by linarith)
  have hδ1 : δ ≤ 1 / 4 := by
    rw [hδ, div_le_iff₀ (by linarith)]; linarith
  have hδK : δ * (ε * tvDist P Q) = h (1 / 2) / 2 := by
    have h1 := hε.ne'
    have h2 : tvDist P Q ≠ 0 := fun h => by rw [h, mul_zero] at hK; exact lt_irrefl _ hK
    rw [hδ]; field_simp
  have hsub : Set.Icc δ (1 - δ) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨lt_of_lt_of_le hδ0 hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc δ (1 - δ) := ⟨by linarith, by linarith⟩
  obtain ⟨α₀, hα₀, hmax⟩ := (isCompact_Icc (a := δ) (b := 1 - δ)).exists_isMaxOn
    ⟨_, hmem⟩ (hcont.mono hsub)
  have hα₀' := hsub hα₀
  refine ⟨α₀, hα₀', fun α hα => ?_⟩
  rw [← ENNReal.toReal_le_toReal (inf_ne_top ε hε P Q _) (inf_ne_top ε hε P Q _)]
  change h α ≤ h α₀
  by_cases hin : α ∈ Set.Icc δ (1 - δ)
  · exact hmax hin
  have hsmall : alphaTilde α ≤ δ := by
    unfold alphaTilde
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hin
    rcases hin with h | h
    · exact (min_le_left _ _).trans h.le
    · exact (min_le_right _ _).trans (by linarith)
  have h1 := hup α hα
  have h2 := mul_le_mul_of_nonneg_right hsmall hK.le
  have h3 : h (1 / 2) ≤ h α₀ := hmax hmem
  linarith

end

end PrivBayesTest.Dev.DualC2

namespace PrivBayesTest

theorem chk_corollary_C_2 {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≠ Q) :
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
        (∃ R S : ProbabilityMeasure X, klTvObj ε P Q α R S = klTvInf ε P Q α) ∧
        (⨅ (RS : ProbabilityMeasure X × ProbabilityMeasure X)
            (_ : InformationTheory.klDiv (RS.1 : Measure X) P
                ≤ ENNReal.ofReal (ε * FoundationsRL.DECLower.tvDist P Q) ∧
              InformationTheory.klDiv (RS.2 : Measure X) Q
                ≤ ENNReal.ofReal (ε * FoundationsRL.DECLower.tvDist P Q)),
            klTvObj ε P Q α RS.1 RS.2) = klTvInf ε P Q α) ∧
      IsCompact ((fun RS : ProbabilityMeasure X × ProbabilityMeasure X =>
          ((fun A : {A : Set X // MeasurableSet A} => (RS.1 : Measure X) A.1),
            (fun A : {A : Set X // MeasurableSet A} => (RS.2 : Measure X) A.1))) ''
        {RS | InformationTheory.klDiv (RS.1 : Measure X) P
                ≤ ENNReal.ofReal (ε * FoundationsRL.DECLower.tvDist P Q) ∧
              InformationTheory.klDiv (RS.2 : Measure X) Q
                ≤ ENNReal.ofReal (ε * FoundationsRL.DECLower.tvDist P Q)}) ∧
      ∃ α₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ R₀ S₀ : ProbabilityMeasure X,
        InformationTheory.klDiv (R₀ : Measure X) P
            ≤ ENNReal.ofReal (ε * FoundationsRL.DECLower.tvDist P Q) ∧
        InformationTheory.klDiv (S₀ : Measure X) Q
            ≤ ENNReal.ofReal (ε * FoundationsRL.DECLower.tvDist P Q) ∧
        (∀ R S : ProbabilityMeasure X, klTvObj ε P Q α₀ R₀ S₀ ≤ klTvObj ε P Q α₀ R S) ∧
        (∀ α ∈ Set.Icc (0 : ℝ) 1, klTvObj ε P Q α R₀ S₀ ≤ klTvObj ε P Q α₀ R₀ S₀) ∧
        ∃ τ ∈ Set.Icc (0 : ℝ) 1, (α₀ ≠ 1 / 2 → τ = 0 ∨ τ = 1) ∧
          InformationTheory.klDiv (R₀ : Measure X) P
              + ENNReal.ofReal (τ * ε * FoundationsRL.DECLower.tvDist (R₀ : Measure X) (S₀ : Measure X)) =
            InformationTheory.klDiv (S₀ : Measure X) Q
              + ENNReal.ofReal ((1 - τ) * ε * FoundationsRL.DECLower.tvDist (R₀ : Measure X) (S₀ : Measure X)) ∧
          ((InformationTheory.klDiv (R₀ : Measure X) P
              + ENNReal.ofReal (τ * ε * FoundationsRL.DECLower.tvDist (R₀ : Measure X) (S₀ : Measure X)) : ENNReal) : EReal) =
            klTvValue ε P Q := by
  have hM : 0 ≤ ε * FoundationsRL.DECLower.tvDist P Q := mul_nonneg hε.le (Dev.Dual.tv_nonneg _ _)
  refine ⟨fun α hα => ?_, ?_, ?_⟩
  · obtain ⟨R, S, h, hR, hS⟩ := Dev.DualC2.exists_min_K ε hε P Q α hα
    refine ⟨⟨R, S, h⟩, le_antisymm ?_ ?_⟩
    · exact iInf_le_of_le (R, S) (iInf_le_of_le ⟨hR, hS⟩ h.le)
    · exact le_iInf fun RS => le_iInf fun _ =>
        Dev.Dual.klTvInf_le ε P Q α _ _ inferInstance inferInstance
  · have h1 := Dev.DualC2.isCompact_ball P _ hM
    have h2 := Dev.DualC2.isCompact_ball Q _ hM
    convert h1.prod h2 using 1
    ext ⟨m, m'⟩
    constructor
    · rintro ⟨⟨R, S⟩, ⟨hR, hS⟩, h⟩
      rw [Prod.mk.injEq] at h
      exact ⟨⟨R, hR, h.1⟩, ⟨S, hS, h.2⟩⟩
    · rintro ⟨⟨R, hR, h⟩, ⟨S, hS, h'⟩⟩
      exact ⟨(R, S), ⟨hR, hS⟩, Prod.ext h h'⟩
  · obtain ⟨α₀, hα₀, hmax⟩ := Dev.DualC2.exists_max ε hε P Q hPQ
    obtain ⟨-, hex, -⟩ := proposition_2_3 ε hε P Q
    obtain ⟨R, S, hmin⟩ := hex α₀ hα₀
    obtain ⟨hKR, hKS⟩ := Dev.DualC2.mem_K ε hε P Q α₀ hα₀ R S hmin
    have hR := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKR
    have hS := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKS
    obtain ⟨τ, hτ, heq, hτ1, hτ0⟩ := Dev.Dual.exists_tau ε hε P Q α₀ hα₀ hmax R S hmin
    have hW : 0 ≤ FoundationsRL.DECLower.tvDist (R : Measure X) S := Dev.Dual.tv_nonneg _ _
    have hα₀' := Set.Ioo_subset_Icc_self hα₀
    have hobj : ∀ α ∈ Set.Icc (0 : ℝ) 1, klTvObj ε P Q α R S = ENNReal.ofReal
        (α * (InformationTheory.klDiv (R : Measure X) P).toReal
          + (1 - α) * (InformationTheory.klDiv (S : Measure X) Q).toReal
          + alphaTilde α * ε * FoundationsRL.DECLower.tvDist (R : Measure X) S) :=
      fun α hα => Dev.Dual.klTvObj_eq ε hε.le P Q _ _ α hα hR hS
    set a := (InformationTheory.klDiv (R : Measure X) P).toReal with ha
    set b := (InformationTheory.klDiv (S : Measure X) Q).toReal with hb
    set W := FoundationsRL.DECLower.tvDist (R : Measure X) S with hWdef
    set V := a + τ * ε * W with hV
    have hform : ∀ α : ℝ, α * a + (1 - α) * b + alphaTilde α * ε * W
        = V - ε * W * (α * τ + (1 - α) * (1 - τ) - alphaTilde α) := by
      intro α
      have hbV : b = V - (1 - τ) * ε * W := by linarith
      have haV : a = V - τ * ε * W := by linarith
      rw [haV, hbV]; ring
    have hsad : α₀ * τ + (1 - α₀) * (1 - τ) - alphaTilde α₀ = 0 := by
      unfold alphaTilde
      rcases lt_trichotomy α₀ (1 / 2) with h | h | h
      · rw [hτ1 h, min_eq_left (by linarith)]; ring
      · rw [h, min_eq_left (by norm_num)]; ring
      · rw [hτ0 h, min_eq_right (by linarith)]; ring
    have hVval : α₀ * a + (1 - α₀) * b + alphaTilde α₀ * ε * W = V := by
      rw [hform, hsad, mul_zero, sub_zero]
    have hVinf : klTvInf ε P Q α₀ = ENNReal.ofReal V := by
      rw [← hmin, hobj α₀ hα₀', hVval]
    have hsum : InformationTheory.klDiv (R : Measure X) P + ENNReal.ofReal (τ * ε * W)
        = ENNReal.ofReal V := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hR]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (mul_nonneg hτ.1 hε.le) hW)]
    refine ⟨α₀, hα₀, R, S, hKR, hKS, ?_, ?_, τ, hτ, ?_, ?_, ?_⟩
    · intro R' S'
      rw [hmin]
      exact Dev.Dual.klTvInf_le ε P Q α₀ _ _ inferInstance inferInstance
    · intro α hα
      rw [hobj α hα, hobj α₀ hα₀', hVval, hform]
      apply ENNReal.ofReal_le_ofReal
      have hk : alphaTilde α ≤ α * τ + (1 - α) * (1 - τ) := by
        have h1 : alphaTilde α ≤ α := min_le_left _ _
        have h2 : alphaTilde α ≤ 1 - α := min_le_right _ _
        have h3 := mul_le_mul_of_nonneg_right h1 hτ.1
        have h4 := mul_le_mul_of_nonneg_right h2 (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ)
        linarith
      have := mul_nonneg (mul_nonneg hε.le hW) (sub_nonneg.2 hk)
      linarith
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr (hτ1 h)
      · exact Or.inl (hτ0 h)
    · exact Dev.Dual.ofReal_balance _ _ hR hS τ ε W hτ hε.le hW heq
    · rw [hsum, ← hVinf]
      unfold klTvValue
      refine le_antisymm ?_ ?_
      · exact le_iSup₂ (f := fun α (_ : α ∈ Set.Ioo (0 : ℝ) 1) =>
          ((klTvInf ε P Q α : ENNReal) : EReal)) α₀ hα₀
      · exact iSup₂_le fun α hα => EReal.coe_ennreal_le_coe_ennreal_iff.2 (hmax α hα)

end PrivBayesTest
end

theorem solution : type_of% @PrivBayesTest.chk_corollary_C_2 := @PrivBayesTest.chk_corollary_C_2
