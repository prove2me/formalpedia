-- Prove2me | solution 2 for Kyprianou.Ch08.StageB.source_result8_9_v2
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-01T03:11:43.474655+00:00
-- url     : https://prove2.me/submissions/3c19b0c2-f008-4058-972a-b105781fec73

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08
open Kyprianou.Ch08.StageB

-- BODY of the round-6 disproof of `Kyprianou.Ch08.StageB.p2m89_unrestricted_occupation_set_identity`.
--
-- The stale statement evaluates the platform's own potential density at the displacement
-- `(x - y)`, whereas the platform's density is
--     unrestrictedPotentialDensity ψ q (W q) z = deriv (Phi ψ) q * exp (-(Phi ψ q) * z) - W (-z)
-- and the ALREADY-PROVED repair twin `p2m89_unrestricted_occupation_set_identity_v2`
-- (33cf8321-6b73-409d-84cc-a8da6fcb2949, submission 9a3f4a2f, ACCEPTED) evaluates it at
-- `(y - x)`.  Its own source note reads: "Correct the sign of the displacement to y - x ...
-- Supersedes ac87340c-1ef1-4c40-a648-ffcee2754928."
--
-- COUNTEREXAMPLE.  Take the deterministic drift-one path on the real line:
--   Ω = ℝ,  P = Measure.dirac 0,  X t ω = t.
-- Its triplet is `(drift = 1, gaussianVariance = 0, ν = 0)`, so ψ β = β and
-- Φ ψ q = q, and the source-certified q-scale family is `W q x = exp (q * x)` on `Ici 0`.
-- The platform's `unrestrictedPotentialDensity ψ 1 (W 1) z` then equals `exp (-z)` for z > 0
-- and `0` for z ≤ 0, so the STALE density `(x - y)` is supported on `y < x`, while the
-- CORRECT density `(y - x)` is supported on `y > x`.
--
-- Fix q = 1, x = 0 and A = Icc (-2) (-1):
--   * RIGHT-HAND SIDE = 0.  Indeed `shifted D.X 0 t ω = t ≥ 0` never lies in A, so the set
--     `{ω | shifted D.X 0 t ω ∈ A}` is empty for every t and the integrand is pointwise zero.
--   * LEFT-HAND SIDE > 0.  On A the stale density equals `exp y ≥ exp (-2)` and
--     `volume (Icc (-2) (-1)) = 1`, so the left-hand side is at least `exp (-2) > 0`.
-- Hence the identity fails and the statement is FALSE.
-- BODY of the round-8 disproof of `Kyprianou.Ch08.StageB.source_result8_9_v2`
-- (whose target type is `Kyprianou.Ch08.StageB.sourceCertificate_result8_9`).
--
-- The platform's own certificate definition `sourceCertificate_result8_9`
-- (Definitions/Def_Kyprianou_Ch08_StageCFoundation_D.lean:441-455) evaluates the
-- unrestricted potential density at the displacement `(x - y)`, whereas the
-- ALREADY-PROVED repair twin `source_result8_9_v3`
-- (187462f1-7ddf-402e-8f78-fa61aba5d226) evaluates it at `(y - x)`.  That twin's own
-- source note reads: "Correct the sign of the displacement to y - x ... Supersedes
-- ac87340c-1ef1-4c40-a648-ffcee2754928."  This is the SAME one-token defect class that
-- was disproved in round 6 for `p2m89_unrestricted_occupation_set_identity`.
--
-- COUNTEREXAMPLE.  Take the deterministic drift-one path on the real line:
--   Omega = R,  P = Measure.dirac 0,  X t omega = t.
-- Its triplet is `(drift = 1, gaussianVariance = 0, nu = 0)`, so psi beta = beta and
-- Phi psi q = q, and the source-certified q-scale family is `W q x = exp (q * x)` on `Ici 0`.
-- The platform's density is
--     unrestrictedPotentialDensity psi q (W q) z = deriv (Phi psi) q * exp (-(Phi psi q) * z) - W (-z)
-- so for `psi = id`, `q = 1` it is `exp (-z)` for `z >= 0` and `0` for `z < 0`.
--
-- With `q = 1` and `x = 0` the STALE density at `(x - y)` is supported on `y <= 0` and
-- equals `exp y` there, while the CORRECT density at `(y - x)` is supported on `y >= 0`.
-- Fix `A = Icc (-2) (-1)`:
--   * The certificate forces `U A = (volume.withDensity (stale density)) A`, and the
--     stale density is `exp y >= exp (-2) > 0` on `A`, so `U A >= exp (-2) > 0`.
--   * The resolvent condition forces `U A = integral over t of exp (-t) * P {omega | t in A}`,
--     and `shifted X 0 t omega = t >= 0` never lands in `Icc (-2) (-1)`, so `U A = 0`.
-- The two constraints bite the SAME `U`, so no such `U` exists: the certificate is FALSE.

namespace Cap89C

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

/-- The derivative of the largest-root function at `q = 1`, for `ψ` the identity. -/
lemma deriv_phi_one : deriv (Phi (fun β => β)) 1 = 1 := by
  have hnear : (fun q : ℝ => Phi (fun β => β) q) =ᶠ[𝓝 (1 : ℝ)] (fun q : ℝ => id q) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with q hq
    have hq' : (0 : ℝ) < q := hq
    exact (phi_id q (le_of_lt hq')).1
  exact (hasDerivAt_id 1).congr_of_eventuallyEq hnear |>.deriv

/-- On the negative half-line the platform's potential density for this model is `exp y`. -/
lemma potentialDensity_neg (y : ℝ) (hy : y < 0) :
    unrestrictedPotentialDensity (fun β => β) 1 (Wd 1) (0 - y) = Real.exp y := by
  rw [unrestrictedPotentialDensity]
  have hphi : Phi (fun β => β) 1 = 1 := (phi_id 1 (by norm_num)).1
  rw [hphi, deriv_phi_one]
  have hwd : Wd 1 (-(0 - y)) = 0 := by
    rw [Wd]
    have hneg : -(0 - y) = y := by ring
    rw [hneg]
    exact if_neg (not_le.mpr hy)
  rw [hwd]
  have hz : (-1 : ℝ) * (0 - y) = y := by ring
  rw [hz]
  ring

/-- A vanishing pointwise integrand makes the lower integral vanish. -/
lemma integral_zero_of_pointwise (f : ℝ≥0 → ℝ≥0∞) (hf : ∀ t, f t = 0) :
    MeasureTheory.lintegral positiveTimeLebesgue f = 0 := by
  have h2 : MeasureTheory.lintegral positiveTimeLebesgue f
      = MeasureTheory.lintegral positiveTimeLebesgue (fun _ : ℝ≥0 => (0 : ℝ≥0∞)) :=
    MeasureTheory.lintegral_congr (fun t => hf t)
  rw [h2]
  exact MeasureTheory.lintegral_zero

end Cap89C


/-- ROUND-8 DISPROOF: `source_result8_9_v2` (i.e. `sourceCertificate_result8_9`) is false.

    The platform's certificate evaluates the unrestricted potential density at the
    displacement `x - y`, while the already-proved repair twin `source_result8_9_v3`
    uses `y - x`.  For the deterministic drift-one path at `q = 1`, `x = 0` and
    `A = Icc (-2) (-1)`, the certificate's own density measure is strictly positive on `A`
    whereas the resolvent identity forces the very same measure to vanish. -/
theorem solution :
    ¬ Kyprianou.Ch08.StageB.sourceCertificate_result8_9 := by
  intro h
  have hψ : IsLaplaceExponent
        (SpectrallyNegativeModel.toData (Measure.dirac 0) Cap89C.Dd) (fun β => β) :=
    Cap89C.isLaplaceExponent_Dd
  have hW : HasSourceScaleFamily (fun β => β) Cap89C.Wd :=
    Cap89C.hasSourceScaleFamily_Dd
  have hA : MeasurableSet (Set.Icc (-(2 : ℝ)) (-1)) := measurableSet_Icc
  obtain ⟨_hDiff, hU⟩ :=
    h ℝ (Measure.dirac 0) Cap89C.Dd (fun β => β) Cap89C.Wd hψ hW 1 0
      (by norm_num : (0 : ℝ) < 1)
  obtain ⟨U, hres, hdens⟩ := hU
  -- (1) The resolvent condition forces `U A = 0`.
  have hset : ∀ t : ℝ≥0,
      {ω | shifted Cap89C.Dd.X 0 t ω ∈ Set.Icc (-(2 : ℝ)) (-1)} = ∅ := by
    intro t
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hmem : shifted Cap89C.Dd.X 0 t ω ∈ Set.Icc (-(2 : ℝ)) (-1) := hω
    have hval : shifted Cap89C.Dd.X 0 t ω = (t : ℝ) := by
      show 0 + Cap89C.Xd t ω = (t : ℝ)
      simp [Cap89C.Xd]
    rw [hval] at hmem
    have hle := (Set.mem_Icc.mp hmem).2
    have hnonneg : (0 : ℝ) ≤ (t : ℝ) := by
      change (0 : ℝ) ≤ t.val
      exact t.prop
    linarith
  have hzero : ∀ t : ℝ≥0,
      (Measure.dirac 0) {ω | shifted Cap89C.Dd.X 0 t ω ∈ Set.Icc (-(2 : ℝ)) (-1)} = 0 := by
    intro t
    rw [hset t]
    exact MeasureTheory.measure_empty
  have hUA : U (Set.Icc (-(2 : ℝ)) (-1)) = 0 := by
    have h := hres.2 (Set.Icc (-(2 : ℝ)) (-1)) hA
    rw [h]
    show MeasureTheory.lintegral positiveTimeLebesgue
      (fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-1 * (t : ℝ))) *
        (Measure.dirac 0) {ω | shifted Cap89C.Dd.X 0 t ω ∈ Set.Icc (-(2 : ℝ)) (-1)}) = 0
    have h2 : MeasureTheory.lintegral positiveTimeLebesgue
        (fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-1 * (t : ℝ))) *
          (Measure.dirac 0) {ω | shifted Cap89C.Dd.X 0 t ω ∈ Set.Icc (-(2 : ℝ)) (-1)})
        = MeasureTheory.lintegral positiveTimeLebesgue (fun _ : ℝ≥0 => (0 : ℝ≥0∞)) :=
      MeasureTheory.lintegral_congr (fun t => by rw [hzero t]; simp)
    rw [h2]
    exact MeasureTheory.lintegral_zero
  -- (2) The certificate's density measure is strictly positive on `A`.
  have hkey : ∀ y ∈ Set.Icc (-(2 : ℝ)) (-1),
      ENNReal.ofReal (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y))
        = ENNReal.ofReal (Real.exp y) := by
    intro y hy
    have hyneg : y < 0 := lt_of_le_of_lt (Set.mem_Icc.mp hy).2 (by norm_num)
    rw [Cap89C.potentialDensity_neg y hyneg]
  have hdom : ∀ y,
      (if y ∈ Set.Icc (-(2 : ℝ)) (-1) then ENNReal.ofReal (Real.exp (-2))
       else ENNReal.ofReal (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)))
      ≤ ENNReal.ofReal (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)) := by
    intro y
    by_cases hy : y ∈ Set.Icc (-(2 : ℝ)) (-1)
    · rw [if_pos hy, hkey y hy]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Set.mem_Icc.mp hy).1)
    · rw [if_neg hy]
  have hconst : (∫⁻ y, (if y ∈ Set.Icc (-(2 : ℝ)) (-1) then ENNReal.ofReal (Real.exp (-2))
          else ENNReal.ofReal (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)))
          ∂(volume.restrict (Set.Icc (-(2 : ℝ)) (-1))))
        = ENNReal.ofReal (Real.exp (-2)) * volume (Set.Icc (-(2 : ℝ)) (-1)) := by
    calc
      _ = ∫⁻ _ : ℝ, ENNReal.ofReal (Real.exp (-2))
          ∂(volume.restrict (Set.Icc (-(2 : ℝ)) (-1))) := by
            apply MeasureTheory.lintegral_congr_ae
            filter_upwards [ae_restrict_of_forall_mem (μ := volume)
              (s := Set.Icc (-(2 : ℝ)) (-1)) measurableSet_Icc (fun y hy => hy)] with y hy
            rw [if_pos hy]
      _ = ENNReal.ofReal (Real.exp (-2))
          * (volume.restrict (Set.Icc (-(2 : ℝ)) (-1))) univ := by
            exact MeasureTheory.lintegral_const (μ := volume.restrict (Set.Icc (-(2 : ℝ)) (-1)))
              (ENNReal.ofReal (Real.exp (-2)))
      _ = ENNReal.ofReal (Real.exp (-2)) * volume (Set.Icc (-(2 : ℝ)) (-1)) := by
            congr 1
            exact MeasureTheory.Measure.restrict_apply_univ (Set.Icc (-(2 : ℝ)) (-1))
  have hL : 0 < (volume.withDensity (fun y : ℝ => ENNReal.ofReal
        (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)))
        (Set.Icc (-(2 : ℝ)) (-1))) := by
    have hbound : (∫⁻ y in Set.Icc (-(2 : ℝ)) (-1),
          ENNReal.ofReal (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)) ∂volume)
        ≥ ENNReal.ofReal (Real.exp (-2)) * volume (Set.Icc (-(2 : ℝ)) (-1)) := by
      have h1 := MeasureTheory.lintegral_mono
        (μ := volume.restrict (Set.Icc (-(2 : ℝ)) (-1)))
        (f := fun y => if y ∈ Set.Icc (-(2 : ℝ)) (-1) then ENNReal.ofReal (Real.exp (-2))
             else ENNReal.ofReal (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)))
        (g := fun y => ENNReal.ofReal (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)))
        hdom
      calc
        ENNReal.ofReal (Real.exp (-2)) * volume (Set.Icc (-(2 : ℝ)) (-1))
            = ∫⁻ a in Set.Icc (-(2 : ℝ)) (-1),
              (if a ∈ Set.Icc (-(2 : ℝ)) (-1) then ENNReal.ofReal (Real.exp (-2))
               else ENNReal.ofReal
                 (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - a))) ∂volume := by
              rw [hconst]
        _ ≤ ∫⁻ a in Set.Icc (-(2 : ℝ)) (-1),
              ENNReal.ofReal (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - a))
              ∂volume := h1
    rw [MeasureTheory.withDensity_apply _ hA]
    have hpos : 0 < ENNReal.ofReal (Real.exp (-2)) :=
      ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    have hvol : volume (Set.Icc (-(2 : ℝ)) (-1)) = 1 := by
      rw [Real.volume_Icc]
      norm_num
    have : ENNReal.ofReal (Real.exp (-2)) * volume (Set.Icc (-(2 : ℝ)) (-1))
        = ENNReal.ofReal (Real.exp (-2)) := by rw [hvol, mul_one]
    exact lt_of_lt_of_le (by rw [this]; exact hpos) hbound
  -- (3) The certificate equates the two, contradiction.
  have hdensA : (volume.withDensity (fun y : ℝ => ENNReal.ofReal
        (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)))
        (Set.Icc (-(2 : ℝ)) (-1))) = U (Set.Icc (-(2 : ℝ)) (-1)) :=
    congrArg (fun m : Measure ℝ => m (Set.Icc (-(2 : ℝ)) (-1))) hdens.symm
  have hzeroL : (volume.withDensity (fun y : ℝ => ENNReal.ofReal
        (unrestrictedPotentialDensity (fun β => β) 1 (Cap89C.Wd 1) (0 - y)))
        (Set.Icc (-(2 : ℝ)) (-1))) = 0 := hdensA.trans hUA
  exact (ne_of_lt hL) hzeroL.symm
