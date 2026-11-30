-- Prove2me | Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
-- name    : LeanNct_Auto_Reduction_BumpFunctions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:29:08.136051+00:00
-- url     : https://prove2.me/theorems/198d5bd1-a00b-52e9-9d6d-c87a349056ee
-- title:
--   Bump Functions
-- statement:
--   Definitions and structural lemmas for Bump Functions, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/BumpFunctions.lean

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
noncomputable def multiplicationOperatorX {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (phi : ℝ → E) : ℝ → E :=
  fun u ↦ u • phi u
noncomputable def aux_T {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (phi : ℝ → E) : ℝ → E :=
  fun x ↦ deriv (multiplicationOperatorX phi) x
noncomputable def C_wideBump (N : ℝ) : ℝ :=
  Real.rpow 2 (3 * N)
noncomputable def C_thetaTOffcenter : ℝ := 133
noncomputable def aux_bf_realRescaled (t : ℝ) (psi : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ t⁻¹ * psi (t⁻¹ * x)
noncomputable def integralFctKernel (psi : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun u ↦ ∫ t : ℝ in Set.Icc 1 2,
    aux_bf_realRescaled t psi (u 0) * aux_bf_realRescaled t psi (u 1) * t⁻¹
noncomputable def aux_integralFctKernelAtScale (s : ℝ) (psi : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  rescaled s (integralFctKernel psi)
noncomputable def aux_integralFctBand (ell : ℤ) : Set ℝ :=
  Set.Icc (-((2 : ℝ) ^ (-ell))) (-((2 : ℝ) ^ (-3 - ell))) ∪
    Set.Icc ((2 : ℝ) ^ (-3 - ell)) ((2 : ℝ) ^ (-ell))
def aux_annulusOne (r R : ℝ) : Set ℝ :=
  {xi | r / R ≤ |xi| ∧ |xi| ≤ R * r}
def aux_productSet (s : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {xi | xi 0 ∈ s ∧ xi 1 ∈ s}
noncomputable def aux_swapTwo (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u 1, u 0]
def aux_bounded (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ Bornology.IsBounded (Set.range f)
universe u
noncomputable def aux_partialFDeriv
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → ℝ → V) : E → ℝ → E →L[ℝ] V :=
  fun x t => (fderiv ℝ F.uncurry (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
theorem aux_partialFDeriv_contDiffOn
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → ℝ → V) (N : ℕ)
    (hF : ContDiffOn ℝ (N + 1) F.uncurry (univ ×ˢ Ioi (0 : ℝ))) :
    ContDiffOn ℝ N (aux_partialFDeriv F).uncurry (univ ×ˢ Ioi (0 : ℝ)) := by
  let L : (E × ℝ →L[ℝ] V) →L[ℝ] E →L[ℝ] V :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) V).flip
      (ContinuousLinearMap.inl ℝ E ℝ)
  have hopen : IsOpen ((univ : Set E) ×ˢ Ioi (0 : ℝ)) :=
    isOpen_univ.prod isOpen_Ioi
  have hderiv : ContDiffOn ℝ N (fderiv ℝ F.uncurry) (univ ×ˢ Ioi (0 : ℝ)) :=
    hF.fderiv_of_isOpen hopen (m := N) (by norm_num)
  have hcomp : ContDiffOn ℝ N (fun p : E × ℝ => L (fderiv ℝ F.uncurry p))
      (univ ×ˢ Ioi (0 : ℝ)) :=
    L.contDiff.comp_contDiffOn hderiv
  change ContDiffOn ℝ N (fun p : E × ℝ =>
    (fderiv ℝ F.uncurry p).comp (ContinuousLinearMap.inl ℝ E ℝ))
    (univ ×ˢ Ioi (0 : ℝ))
  exact hcomp
theorem aux_partialFDeriv_hasFDerivAt_of_contDiffOn
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → ℝ → V)
    (hF : ContDiffOn ℝ 1 F.uncurry (univ ×ˢ Ioi (0 : ℝ)))
    (x : E) (t : ℝ) (ht : 0 < t) :
    HasFDerivAt (fun y => F y t) (aux_partialFDeriv F x t) x := by
  have hopen : IsOpen ((univ : Set E) ×ˢ Ioi (0 : ℝ)) :=
    isOpen_univ.prod isOpen_Ioi
  have hpt : (x, t) ∈ (univ : Set E) ×ˢ Ioi (0 : ℝ) := ⟨mem_univ _, ht⟩
  have hd : DifferentiableAt ℝ F.uncurry (x, t) :=
    (hF.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hpt)
  have htotal : HasFDerivAt F.uncurry (fderiv ℝ F.uncurry (x, t)) (x, t) :=
    hd.hasFDerivAt
  have hin : HasFDerivAt (fun y : E => (y, t))
      (ContinuousLinearMap.inl ℝ E ℝ) x := by
    simpa using ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt (x := x)).add_const (0, t)
  change HasFDerivAt (fun y => F y t)
    ((fderiv ℝ F.uncurry (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x
  convert htotal.comp x hin using 1
  funext y
  rfl
theorem aux_hasFDerivAt_setIntegral_Icc_of_continuousOn
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (F : E → ℝ → V) (D : E → ℝ → E →L[ℝ] V)
    (hF : ContinuousOn F.uncurry (univ ×ˢ Ioi (0 : ℝ)))
    (hD : ContinuousOn D.uncurry (univ ×ˢ Ioi (0 : ℝ)))
    (hderiv : ∀ x t, 0 < t → HasFDerivAt (fun y => F y t) (D x t) x)
    (x : E) :
    HasFDerivAt (fun y => ∫ t : ℝ in Icc (1 : ℝ) 2, F y t)
      (∫ t : ℝ in Icc (1 : ℝ) 2, D x t) x := by
  have hsliceF (y : E) : ContinuousOn (F y) (Icc (1 : ℝ) 2) := by
    refine hF.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro t ht
    exact ⟨mem_univ _, lt_of_lt_of_le zero_lt_one ht.1⟩
  have hsliceD (y : E) : ContinuousOn (D y) (Icc (1 : ℝ) 2) := by
    refine hD.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro t ht
    exact ⟨mem_univ _, lt_of_lt_of_le zero_lt_one ht.1⟩
  have hsub : (Metric.closedBall x 1 : Set E) ×ˢ Icc (1 : ℝ) 2 ⊆
      (univ : Set E) ×ˢ Ioi (0 : ℝ) := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact ⟨mem_univ _, lt_of_lt_of_le zero_lt_one ht.1⟩
  obtain ⟨C, hC⟩ :=
    ((ProperSpace.isCompact_closedBall x 1).prod isCompact_Icc).bddAbove_image
      (hD.mono hsub).norm
  let s : Set E := Metric.ball x 1
  have hs : s ∈ nhds x := by
    exact Metric.ball_mem_nhds _ zero_lt_one
  have hFmeas : ∀ᶠ y in nhds x,
      AEStronglyMeasurable (F y) (volume.restrict (Icc (1 : ℝ) 2)) := by
    filter_upwards [] with y
    exact (hsliceF y).aestronglyMeasurable measurableSet_Icc
  have hFint : Integrable (F x) (volume.restrict (Icc (1 : ℝ) 2)) := by
    exact (hsliceF x).integrableOn_compact isCompact_Icc
  have hDmeas : AEStronglyMeasurable (D x) (volume.restrict (Icc (1 : ℝ) 2)) := by
    exact (hsliceD x).aestronglyMeasurable measurableSet_Icc
  have hbound : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (1 : ℝ) 2)),
      ∀ y ∈ s, ‖D y t‖ ≤ (fun _ : ℝ => C) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    apply hC
    refine ⟨(y, t), ?_, ?_⟩
    · constructor
      · change dist y x < 1 at hy
        exact Metric.mem_closedBall.mpr hy.le
      · exact ht
    · rfl
  have hCint : Integrable (fun _ : ℝ => C) (volume.restrict (Icc (1 : ℝ) 2)) := by
    exact continuous_const.integrableOn_Icc
  have hdiff : ∀ᵐ t : ℝ ∂(volume.restrict (Icc (1 : ℝ) 2)),
      ∀ y ∈ s, HasFDerivAt (fun y => F y t) (D y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht y hy
    exact hderiv y t (lt_of_lt_of_le zero_lt_one ht.1)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hFmeas hFint hDmeas hbound hCint hdiff
theorem aux_contDiff_setIntegral_Icc_of_contDiffOn
    {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (F : E → ℝ → V) (N : ℕ)
    (hF : ContDiffOn ℝ (N + 1) F.uncurry (univ ×ˢ Ioi (0 : ℝ))) :
    ContDiff ℝ N (fun x => ∫ t : ℝ in Icc (1 : ℝ) 2, F x t) := by
  induction N generalizing V with
  | zero =>
      have hderiv := aux_hasFDerivAt_setIntegral_Icc_of_continuousOn F
        (aux_partialFDeriv F) hF.continuousOn
        (aux_partialFDeriv_contDiffOn F 0 (by simpa using hF)).continuousOn
        (aux_partialFDeriv_hasFDerivAt_of_contDiffOn F hF)
      have hdiff : Differentiable ℝ
          (fun x => ∫ t : ℝ in Icc (1 : ℝ) 2, F x t) :=
        fun x => (hderiv x).differentiableAt
      exact contDiff_zero.mpr hdiff.continuous
  | succ N ih =>
      have hFone : ContDiffOn ℝ 1 F.uncurry (univ ×ˢ Ioi (0 : ℝ)) :=
        hF.of_le (by norm_num)
      have hD : ContDiffOn ℝ (N + 1) (aux_partialFDeriv F).uncurry
          (univ ×ˢ Ioi (0 : ℝ)) := by
        exact aux_partialFDeriv_contDiffOn F (N + 1) (by
          simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hF)
      have hIntD : ContDiff ℝ N
          (fun x => ∫ t : ℝ in Icc (1 : ℝ) 2, aux_partialFDeriv F x t) :=
        ih (aux_partialFDeriv F) hD
      have hdiff : Differentiable ℝ
          (fun x => ∫ t : ℝ in Icc (1 : ℝ) 2, F x t) := by
        intro x
        exact (aux_hasFDerivAt_setIntegral_Icc_of_continuousOn F (aux_partialFDeriv F)
          hFone.continuousOn hD.continuousOn
          (aux_partialFDeriv_hasFDerivAt_of_contDiffOn F hFone) x).differentiableAt
      have hderiv : fderiv ℝ (fun x => ∫ t : ℝ in Icc (1 : ℝ) 2, F x t) =
          fun x => ∫ t : ℝ in Icc (1 : ℝ) 2, aux_partialFDeriv F x t := by
        funext x
        exact (aux_hasFDerivAt_setIntegral_Icc_of_continuousOn F (aux_partialFDeriv F)
          hFone.continuousOn hD.continuousOn
          (aux_partialFDeriv_hasFDerivAt_of_contDiffOn F hFone) x).fderiv
      have htarget : ContDiff ℝ ((N : WithTop ℕ∞) + 1)
          (fun x => ∫ t : ℝ in Icc (1 : ℝ) 2, F x t) := by
        rw [contDiff_succ_iff_fderiv]
        refine ⟨hdiff, ?_, ?_⟩
        · simp
        · rw [hderiv]
          exact hIntD
      simpa only [Nat.cast_add, Nat.cast_one] using htarget
theorem aux_contDiff_infty_setIntegral_Icc_of_contDiffOn
    {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (F : E → ℝ → V)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F.uncurry (univ ×ˢ Ioi (0 : ℝ))) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x => ∫ t : ℝ in Icc (1 : ℝ) 2, F x t) := by
  rw [contDiff_infty]
  intro N
  have hN : (N + 1 : ℕ∞) ≤ ⊤ := le_top
  exact aux_contDiff_setIntegral_Icc_of_contDiffOn F N
    (hF.of_le (by exact_mod_cast hN))
noncomputable def aux_integralFctFourierKernel (psi : SchwartzMap ℝ ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℂ :=
  fun xi => ∫ t : ℝ in Icc (1 : ℝ) 2,
    FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi 0) *
      FourierTransform.fourier (fun x : ℝ => (psi x : ℂ)) (t * xi 1) *
        ((t⁻¹ : ℝ) : ℂ)
theorem aux_integralFctFourierKernel_smooth (psi : SchwartzMap ℝ ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (aux_integralFctFourierKernel psi) := by
  let q : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    let psiC : SchwartzMap ℝ ℂ :=
      SchwartzMap.postcompCLM Complex.ofRealCLM psi
    have hs : ContDiff ℝ (⊤ : ℕ∞) (FourierTransform.fourier psiC : ℝ → ℂ) :=
      (FourierTransform.fourier psiC).smooth _
    have hpsiC : (psiC : ℝ → ℂ) = fun x : ℝ => (psi x : ℂ) := by
      funext x
      simp [psiC, SchwartzMap.postcompCLM_apply]
    rw [SchwartzMap.fourier_coe, hpsiC] at hs
    exact hs
  have hjoint : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
        q (p.2 * p.1 0) * q (p.2 * p.1 1) * ((p.2⁻¹ : ℝ) : ℂ))
      (univ ×ˢ Ioi (0 : ℝ)) := by
    have hne : ∀ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ Ioi (0 : ℝ),
        p.2 ≠ 0 := by
      rintro ⟨u, t⟩ ⟨-, ht⟩
      exact ne_of_gt ht
    have hcoord0 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 * p.1 0)
        (univ ×ˢ Ioi (0 : ℝ)) := by fun_prop
    have hcoord1 : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2 * p.1 1)
        (univ ×ˢ Ioi (0 : ℝ)) := by fun_prop
    have hinvR : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => p.2⁻¹)
        (univ ×ˢ Ioi (0 : ℝ)) := by
      fun_prop
    have hinvC : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => ((p.2⁻¹ : ℝ) : ℂ))
        (univ ×ˢ Ioi (0 : ℝ)) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn hinvR
    exact ((hq.comp_contDiffOn hcoord0).mul (hq.comp_contDiffOn hcoord1)).mul hinvC
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun xi : EuclideanSpace ℝ (Fin 2) => ∫ t : ℝ in Icc (1 : ℝ) 2,
      q (t * xi 0) * q (t * xi 1) * ((t⁻¹ : ℝ) : ℂ))
  exact aux_contDiff_infty_setIntegral_Icc_of_contDiffOn _ hjoint
noncomputable def aux_integralFctFourierKernelPlaneEquiv :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
theorem aux_integralFctFourierKernelPlaneEquiv_apply
    (u : EuclideanSpace ℝ (Fin 2)) :
    aux_integralFctFourierKernelPlaneEquiv u = (u 0, u 1) := by
  simp [aux_integralFctFourierKernelPlaneEquiv]
theorem aux_integralFctFourierKernel_compact (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 2)) :
    HasCompactSupport (aux_integralFctFourierKernel psi) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    aux_integralFctFourierKernelPlaneEquiv ⁻¹'
      (Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2) ×ˢ
        Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2))
  have hinterval : IsCompact (Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2)) := isCompact_Icc
  have hK : IsCompact K := by
    exact (aux_integralFctFourierKernelPlaneEquiv.toHomeomorph.isCompact_preimage).mpr
      (hinterval.prod hinterval)
  have hcoord_zero (x : ℝ) (hx : x ∉ Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2))
      (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      FourierTransform.fourier (fun y : ℝ => (psi y : ℂ)) (t * x) = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    apply hx
    have hmem' := hsupp hmem
    unfold aux_annulusOne at hmem'
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have htx : |t * x| ≤ (2 : ℝ) ^ 2 := by
      simpa using hmem'.2
    have hxabs : |x| ≤ (2 : ℝ) ^ 2 := by
      calc
        |x| = 1 * |x| := by ring
        _ ≤ t * |x| := mul_le_mul_of_nonneg_right ht.1 (abs_nonneg x)
        _ = |t * x| := by rw [abs_mul, abs_of_pos htpos]
        _ ≤ (2 : ℝ) ^ 2 := htx
    exact abs_le.mp hxabs
  apply HasCompactSupport.intro hK
  intro u hu
  have hu' : ¬ (u 0 ∈ Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2) ∧
      u 1 ∈ Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2)) := by
    intro huu
    apply hu
    change aux_integralFctFourierKernelPlaneEquiv u ∈
      (Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2) ×ˢ
        Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2))
    rw [aux_integralFctFourierKernelPlaneEquiv_apply]
    exact huu
  unfold aux_integralFctFourierKernel
  by_cases h0 : u 0 ∈ Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2)
  · have h1 : u 1 ∉ Icc (-((2 : ℝ) ^ 2)) ((2 : ℝ) ^ 2) := fun h1 => hu' ⟨h0, h1⟩
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hcoord_zero (u 1) h1 t ht]
    simp
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [hcoord_zero (u 0) h0 t ht]
    simp
noncomputable def aux_integralFctFourierKernelSchwartz (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 2)) :
    SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ :=
  (aux_integralFctFourierKernel_compact psi hsupp).toSchwartzMap
    (aux_integralFctFourierKernel_smooth psi)
noncomputable def integralFctKernelSchwartz (psi : SchwartzMap ℝ ℝ)
    (hsupp : Function.support
      (FourierTransform.fourier (fun x : ℝ => (psi x : ℂ))) ⊆
        aux_annulusOne 1 ((2 : ℝ) ^ 2)) :
    SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℝ :=
  SchwartzMap.postcompCLM Complex.reCLM
    (FourierTransform.fourierInv (aux_integralFctFourierKernelSchwartz psi hsupp))
noncomputable def aux_swapTwoLinearIsometry :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)
end
end Auto


