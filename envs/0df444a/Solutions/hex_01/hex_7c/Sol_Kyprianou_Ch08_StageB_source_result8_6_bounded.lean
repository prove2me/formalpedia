-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result8_6_bounded
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-11-30T19:33:38.527228+00:00
-- url     : https://prove2.me/submissions/23f888ee-b04d-4bee-a307-481b586ed479

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch08
open Kyprianou.Ch08.StageB

-- BODY of the round-5 disproof of `Kyprianou.Ch08.StageB.source_result8_6_bounded`.
--
-- COUNTEREXAMPLE.  Take the deterministic drift-one path on the real line:
--   Ω = ℝ,  P = Measure.dirac 0,  X t ω = t.
-- Its Lévy–Khintchine triplet is `(drift = 1, gaussianVariance = 0, ν = 0)`, so the
-- bounded-variation hypothesis `HasBoundedVariationTriplet σ ν` holds, while the
-- platform's own `bvDrift a ν = -a - ∫ x in Ioo (-1) 0, x ∂ν` gives
--   bvDrift D.triplet.drift D.triplet.levyMeasure = bvDrift 1 0 = -1 < 0,
-- contradicting the target's `0 < bvDrift D.triplet.drift D.triplet.levyMeasure`.
--
-- The Laplace exponent is `ψ β = β` and the 1-scale family is `W q x = exp (q * x)`
-- on `Ici 0`, zero on the negative half line.
namespace Cap86B

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch08
open Kyprianou.Ch08.StageB

/-- The deterministic drift-one path on the real line: `X t ω = t`. -/
def Xd : ℝ≥0 → ℝ → ℝ := fun t _ => (t : ℝ)

/-- The zero Lévy measure. -/
def nu0 : Measure ℝ := (0 : Measure ℝ)

/-- The Lévy–Khintchine triplet of a deterministic drift-one path. -/
def trip : ProbabilityTheory.LevyKhintchineTriple where
  drift := 1
  gaussianVariance := 0
  levyMeasure := nu0
  levyMeasure_isLevyMeasure := by
    constructor
    · simp [nu0]
    · rw [show nu0 = (0 : Measure ℝ) from rfl]
      rw [MeasureTheory.lintegral_zero_measure]
      exact ENNReal.zero_lt_top

/-- Every family of functions is independent with respect to the Dirac measure. -/
lemma iIndepFun_dirac {ι : Type} (f : ∀ i : ι, ℝ → ℝ) : iIndepFun f (Measure.dirac 0) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _H
  by_cases hall : ∀ i ∈ S, (0 : ℝ) ∈ f i ⁻¹' sets i
  · have hmem : (0 : ℝ) ∈ (⋂ i ∈ S, f i ⁻¹' sets i) :=
      Set.mem_iInter₂.2 fun i hi => hall i hi
    have hprod : (∏ i ∈ S, (Measure.dirac 0) (f i ⁻¹' sets i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      exact Measure.dirac_apply_of_mem (hall i hi)
    rw [Measure.dirac_apply_of_mem hmem, hprod]
  · obtain ⟨i₀, hi₀, hnot⟩ : ∃ i ∈ S, (0 : ℝ) ∉ f i ⁻¹' sets i := by
      by_contra hcon
      push_neg at hcon
      exact hall hcon
    have hnotmem : (0 : ℝ) ∉ (⋂ i ∈ S, f i ⁻¹' sets i) := by
      intro hh
      exact hnot (Set.mem_iInter₂.1 hh i₀ hi₀)
    have hzero : (Measure.dirac 0) (f i₀ ⁻¹' sets i₀) = 0 := by
      rw [Measure.dirac_apply]
      rw [indicator_of_notMem (fun hh => hnot hh)]
    have hprod : (∏ i ∈ S, (Measure.dirac 0) (f i ⁻¹' sets i)) = 0 :=
      Finset.prod_eq_zero hi₀ hzero
    rw [Measure.dirac_apply, indicator_of_notMem hnotmem, hprod]

/-- The deterministic drift-one path is a Lévy process for the Dirac measure. -/
lemma isLevyProcess_Xd : ProbabilityTheory.IsLevyProcess Xd (Measure.dirac 0) := by
  refine
    { start_zero := ?_
      indep_increments := ?_
      stationary_increments := ?_
      cadlag_ae := ?_ }
  · funext ω
    simp [Xd]
  · intro n t hmono
    exact iIndepFun_dirac (ι := Fin n)
      (fun k => ProbabilityTheory.increment Xd (t k.castSucc) (t k.succ))
  · intro s h
    have heq : ProbabilityTheory.increment Xd s (s + h)
        = ProbabilityTheory.increment Xd 0 h := by
      funext ω
      simp only [ProbabilityTheory.increment, Xd]
      push_cast
      ring
    rw [heq]
    have hmeas : Measurable (ProbabilityTheory.increment Xd 0 h) := by
      have hfun : ProbabilityTheory.increment Xd 0 h
          = fun _ : ℝ => ((h : ℝ≥0) : ℝ) - 0 := by
        funext ω
        rfl
      rw [hfun]
      exact measurable_const
    exact IdentDistrib.refl hmeas.aemeasurable
  · have hcad : IsCadlag (fun t : ℝ≥0 => (t : ℝ)) := by
      intro t
      have hcont : ContinuousWithinAt (fun s : ℝ≥0 => (s : ℝ)) (Set.Ici t) t :=
        NNReal.continuous_coe.continuousWithinAt
      have hleft : ContinuousWithinAt (fun s : ℝ≥0 => (s : ℝ)) (Set.Iio t) t :=
        NNReal.continuous_coe.continuousWithinAt
      exact ⟨hcont, ⟨(t : ℝ), hleft⟩⟩
    simpa only [MeasureTheory.ae_dirac_eq, Filter.eventually_pure, Xd] using hcad

/-- The model: the deterministic drift-one path, with its triplet. -/
def Dd : SpectrallyNegativeModel ℝ (Measure.dirac 0) where
  X := Xd
  levy := isLevyProcess_Xd
  triplet := trip
  characteristic := by
    intro t ξ
    have hmap : (Measure.dirac 0 : Measure ℝ).map (Xd t) = Measure.dirac ((t : ℝ)) :=
      Measure.map_dirac' measurable_const 0
    have htriple : Kyprianou.Ch01.levyTripleExponent trip ξ = Complex.I * ((ξ : ℝ) : ℂ) := by
      unfold Kyprianou.Ch01.levyTripleExponent
      rw [show trip.drift = 1 from rfl]
      rw [show trip.gaussianVariance = 0 from rfl]
      rw [show trip.levyMeasure = (0 : Measure ℝ) from rfl]
      rw [MeasureTheory.integral_zero_measure]
      push_cast
      norm_num
    rw [hmap, charFun_apply_real, integral_dirac, htriple]
    apply congrArg Complex.exp
    push_cast
    ring
  negativeJumps := by
    rw [show trip.levyMeasure = (0 : Measure ℝ) from rfl]
    simp
  gaussianCoefficient := 0
  gaussianNonnegative := by
    simp
  gaussianVarianceMatch := by
    show (0 : ℝ) ^ 2 = ((trip.gaussianVariance : ℝ))
    simp [trip]
  excludesNegativeSubordinator := by
    simp only [MeasureTheory.ae_dirac_eq, Filter.eventually_pure]
    intro h
    have h01 := h (by simp : (0 : ℝ≥0) ≤ (1 : ℝ≥0))
    simp only [Xd, NNReal.coe_zero] at h01
    norm_num at h01

/-- The Laplace exponent of the model is the identity `ψ β = β`. -/
lemma isLaplaceExponent_Dd :
    IsLaplaceExponent (SpectrallyNegativeModel.toData (Measure.dirac 0) Dd) (fun β => β) := by
  intro β t hβ ht
  have ht0 : ((t : ℝ≥0) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt ht)
  have hlaw : (SpectrallyNegativeModel.toData (Measure.dirac 0) Dd).law = (Measure.dirac 0) := rfl
  have hX : (SpectrallyNegativeModel.toData (Measure.dirac 0) Dd).X = Xd := rfl
  constructor
  · have hfin : IsFiniteMeasure (Measure.dirac (0 : ℝ)) := by
      rw [MeasureTheory.isFiniteMeasure_iff, Measure.dirac_apply_of_mem (Set.mem_univ 0)]
      simp
    have h : Integrable (fun _ : ℝ => Real.exp (β * ((t : ℝ≥0) : ℝ))) (Measure.dirac 0) :=
      (MeasureTheory.integrable_const_iff (c := Real.exp (β * ((t : ℝ≥0) : ℝ)))).mpr (Or.inr hfin)
    rw [hlaw, hX]
    simp only [Xd]
    exact h
  · have hint : (∫ ω : ℝ, Real.exp (β * ((t : ℝ≥0) : ℝ)) ∂(Measure.dirac (0 : ℝ)))
        = Real.exp (β * ((t : ℝ≥0) : ℝ)) := by
      rw [integral_dirac]
    have hdiv : (β * ((t : ℝ≥0) : ℝ)) / ((t : ℝ≥0) : ℝ) = β := by
      field_simp [ht0]
    rw [hlaw, hX]
    simp only [Xd]
    rw [hint, Real.log_exp, hdiv]

/-- The scale family of the model: `W q x = exp (q * x)` for `x ≥ 0`. -/
noncomputable def Wd (q x : ℝ) : ℝ := if 0 ≤ x then Real.exp (q * x) else 0

/-- The supremum of the roots of `ψ β = q`, for `ψ` the identity. -/
lemma phi_id (q : ℝ) (hq : 0 ≤ q) :
    Phi (fun β => β) q = q ∧ q ∈ RightRootSet (fun β => β) q := by
  have hsingle : RightRootSet (fun β => β) q = {q} := by
    rw [RightRootSet]
    ext b
    constructor
    · rintro ⟨h1, h2⟩
      exact h2
    · rintro rfl
      exact ⟨hq, rfl⟩
  constructor
  · rw [Phi, hsingle]
    exact le_antisymm
      (csSup_le ⟨q, by simp⟩ (by rintro _ ⟨_, rfl⟩; exact le_rfl))
      (le_csSup (bddAbove_singleton) (by simp))
  · rw [RightRootSet]
    exact ⟨hq, rfl⟩

/-- The model has a source-certified scale family. -/
lemma hasSourceScaleFamily_Dd : HasSourceScaleFamily (fun β => β) Wd := by
  intro q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hphi, hmem⟩ := phi_id q hq
    refine ⟨hq, ?_, ?_⟩
    · rw [hphi]
      exact hmem
    · intro β hβ
      rw [RightRootSet] at hβ
      obtain ⟨hβ0, hβ1⟩ := hβ
      rw [hphi]
      have : β = q := hβ1
      exact this.le
  · intro x hx
    rw [Wd]
    exact if_neg (not_le.mpr hx)
  · intro x
    by_cases hx : 0 ≤ x
    · rw [Wd, if_pos hx]
      exact Real.exp_nonneg (q * x)
    · rw [Wd, if_neg hx]
  · have hexp : Continuous (fun x : ℝ => Real.exp (q * x)) := by
      fun_prop
    refine ContinuousOn.congr hexp.continuousOn ?_
    intro x hx
    have hx0 : 0 ≤ x := by simpa using hx
    rw [Wd, if_pos hx0]
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := by simpa using ha
    have hb0 : 0 ≤ b := by simpa using hb
    rw [Wd, if_pos ha0]
    rw [Wd, if_pos hb0]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hq)
  · intro β hβ hφ
    have hβq : 0 < β - q := by
      obtain ⟨hphi, _⟩ := phi_id q hq
      rw [hphi] at hφ
      linarith
    have hpoint : ∀ x : ℝ, 0 ≤ x →
        Real.exp (-β * x) * Wd q x = Real.exp (-((β - q) * x)) := by
      intro x hx0
      rw [Wd, if_pos hx0]
      rw [← Real.exp_add]
      congr 1
      ring
    have heq : (fun x : ℝ => Real.exp (-β * x) * Wd q x)
        =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          (fun x : ℝ => Real.exp (-((β - q) * x))) := by
      filter_upwards [ae_restrict_of_forall_mem (μ := volume) (s := Set.Ioi (0 : ℝ))
        (measurableSet_Ioi) (fun x hx => (Set.mem_Ioi.mp hx).le)] with x hx
      exact hpoint x hx
    have hinter : (∫ x : ℝ in Set.Ioi 0, Real.exp (-β * x) * Wd q x)
        = (∫ x : ℝ in Set.Ioi 0, Real.exp (-((β - q) * x))) := by
      apply integral_congr_ae
      exact heq
    have hint : IntegrableOn (fun x : ℝ => Real.exp (-((β - q) * x))) (Set.Ioi 0) volume := by
      rw [integrableOn_Ioi_comp_mul_left_iff (fun y => Real.exp (-y)) 0 hβq]
      rw [mul_zero]
      exact integrableOn_exp_neg_Ioi 0
    have hscale : (∫ x : ℝ in Set.Ioi 0, Real.exp (-((β - q) * x))) = (β - q)⁻¹ := by
      rw [integral_comp_mul_left_Ioi (fun y => Real.exp (-y)) 0 hβq]
      rw [mul_zero, integral_exp_neg_Ioi 0]
      simp [smul_eq_mul]
    constructor
    · exact hint.congr heq.symm
    · rw [hinter, hscale]

end Cap86B
/-- ROUND-5 DISPROOF: `source_result8_6_bounded` is false.

    The model is the deterministic drift-one path `X t ω = t` on the real line
    with the Dirac measure at 0.  Its triplet is `(drift = 1, gaussian = 0,
    levyMeasure = 0)`, so the bounded-variation condition holds, but the
    platform's own drift `bvDrift a ν = -a - ∫ x in Ioo (-1) 0, x ∂ν` gives
    `bvDrift D.triplet.drift D.triplet.levyMeasure = -1 < 0`, whereas the stale
    statement demands `0 < bvDrift D.triplet.drift D.triplet.levyMeasure`. -/
theorem solution :
    ¬ (∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ q : ℝ, 0 ≤ q →
        (HasBoundedVariationTriplet
          D.gaussianCoefficient D.triplet.levyMeasure →
          0 < bvDrift D.triplet.drift D.triplet.levyMeasure ∧
          W q 0 =
            (bvDrift D.triplet.drift D.triplet.levyMeasure)⁻¹)) := by
  intro h
  have hψ : IsLaplaceExponent
        (SpectrallyNegativeModel.toData (Measure.dirac 0) Cap86B.Dd) (fun β => β) :=
    Cap86B.isLaplaceExponent_Dd
  have hW : HasSourceScaleFamily (fun β => β) Cap86B.Wd :=
    Cap86B.hasSourceScaleFamily_Dd
  have hbv : HasBoundedVariationTriplet
      Cap86B.Dd.gaussianCoefficient Cap86B.Dd.triplet.levyMeasure := by
    constructor
    · rfl
    · rw [show Cap86B.Dd.triplet.levyMeasure = (0 : Measure ℝ) from rfl]
      have hz : (∫⁻ x in Set.Ioo (-1 : ℝ) 0, ENNReal.ofReal |x|
          ∂((0 : Measure ℝ))) = 0 := by
        rw [Measure.restrict_zero]
        exact MeasureTheory.lintegral_zero_measure _
      rw [hz]
      exact ENNReal.zero_lt_top
  have hconj :
      0 < bvDrift Cap86B.Dd.triplet.drift Cap86B.Dd.triplet.levyMeasure ∧
      Cap86B.Wd 0 0 =
        (bvDrift Cap86B.Dd.triplet.drift Cap86B.Dd.triplet.levyMeasure)⁻¹ :=
    h ℝ (Measure.dirac 0) Cap86B.Dd (fun β => β) Cap86B.Wd hψ hW 0 (le_refl 0) hbv
  have hbv1 : bvDrift Cap86B.Dd.triplet.drift Cap86B.Dd.triplet.levyMeasure = -1 := by
    rw [bvDrift]
    rw [show Cap86B.Dd.triplet.drift = 1 from rfl]
    rw [show Cap86B.Dd.triplet.levyMeasure = (0 : Measure ℝ) from rfl]
    have hz : (∫ x in Set.Ioo (-1 : ℝ) 0, x ∂((0 : Measure ℝ))) = 0 := by
      rw [Measure.restrict_zero]
      exact MeasureTheory.integral_zero_measure _
    rw [hz]
    ring
  have h1 := hconj.1
  rw [hbv1] at h1
  linarith
