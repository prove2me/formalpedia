-- Prove2me | solution 1 for crouzeix_palencia_of_smoothJordan_exhaustion_support_scalarCompanion_approximation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:21:14.384127+00:00
-- url     : https://prove2.me/submissions/b5d70ecc-7784-421e-94fb-431b486b95e7

import Definitions.hex_ff.hex_7b.Def_Operator_Crouzeix_ResolventContourHomotopy
import Definitions.hex_37.hex_35.Def_Operator_Crouzeix_PalenciaSmoothApproximation
import Definitions.hex_b2.hex_d1.Def_Operator_Crouzeix_PolynomialCauchyFromResolventMass
import Definitions.hex_8e.hex_87.Def_Operator_Crouzeix_ResolventCauchyKernel
import Definitions.hex_67.hex_56.Def_Operator_Crouzeix_ScalarCompanionBoundaryMeasureMass
import Definitions.hex_68.hex_3f.Def_Operator_Crouzeix_ScalarCompanionRadialAssembly
import Definitions.hex_13.hex_25.Def_Operator_Crouzeix_SmoothJordanExhaustion
import Theorems.hex_08.hex_23.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_carrier
import Theorems.hex_5c.hex_fe.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam
import Theorems.hex_b9.hex_05.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_deriv
import Theorems.hex_8f.hex_f6.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_closure_carrier
import Theorems.hex_d5.hex_b7.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_frontier_carrier
import Theorems.hex_6a.hex_7e.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_outwardNormal
import Theorems.hex_20.hex_32.Thm_SmoothJordanDomain_reverseOrientation_hasMergelyanPolynomialApproximation_iff
import Theorems.hex_28.hex_e5.Thm_SmoothJordanDomain_canonicalOrientation_hasMergelyanPolynomialApproximation_iff
import Theorems.hex_d6.hex_f8.Thm_crouzeix_palencia_of_smoothJordan_exhaustion_cauchy_support_tendsto_polynomial_companions
import Theorems.hex_ec.hex_48.Thm_SmoothJordanDomain_canonicalOrientation_carrier
import Theorems.hex_2b.hex_3f.Thm_SmoothJordanDomain_frontier_infinite
import Theorems.hex_6a.hex_fe.Thm_SmoothJordanDomain_reverseOrientation_boundaryParam
import Theorems.hex_b6.hex_a9.Thm_SmoothJordanDomain_reverseOrientation_carrier
import Theorems.hex_e8.hex_9c.Thm_canonicalNormal_support_all_of_Ioc
import Theorems.hex_b4.hex_12.Thm_contourIntegral_resolvent_eq_two_pi_I_smul_one_of_oriented_convex_carrier
import Theorems.hex_0e.hex_0b.Thm_crouzeixBoundaryPhaseContractive_of_oriented_carrier_point
import Theorems.hex_f3.hex_09.Thm_crouzeixPolynomialAuxiliaryOperator_smul
import Theorems.hex_05.hex_d1.Thm_crouzeixPolynomialBoundaryPhaseTransform_zero
import Theorems.hex_24.hex_2e.Thm_crouzeixPolynomialScalarCompanionBoundaryValue_zero
import Theorems.hex_80.hex_1c.Thm_crouzeixPolynomialScalarCompanionDeriv_zero
import Theorems.hex_64.hex_91.Thm_crouzeixPolynomialScalarCompanionRegularized_zero
import Theorems.hex_ff.hex_60.Thm_crouzeixPolynomialScalarCompanion_zero
import Theorems.hex_0b.hex_4d.Thm_crouzeixScalarCauchyKernel_eq_one_of_oriented_carrier
import Theorems.hex_d5.hex_51.Thm_exists_continuous_scalarCompanion_approximation_of_boundaryPhaseTransform_radial
import Theorems.hex_46.hex_3b.Thm_exists_tendsto_polynomial_companions_of_uniform_approximation
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_a4.hex_12.Thm_polynomialSupNorm_nonneg
import Theorems.hex_9b.hex_40.Thm_polynomial_aeval_eq_normalized_contourIntegral_of_resolvent_mass
import Theorems.hex_07.hex_61.Thm_polynomial_eq_zero_of_polynomialSupNorm_eq_zero
import Theorems.hex_4a.hex_a7.Thm_spectrum_subset_closure_numericalRange
import Theorems.hex_fc.hex_92.Thm_tendsto_aeval_to_crouzeixAuxiliaryOperator_of_boundary_approximation
attribute [local simp] SmoothJordanDomain.canonicalOrientation_carrier
attribute [local simp] SmoothJordanDomain.reverseOrientation_boundaryParam
attribute [local simp] SmoothJordanDomain.reverseOrientation_carrier
attribute [local simp] crouzeixPolynomialBoundaryPhaseTransform_zero
attribute [local simp] crouzeixPolynomialScalarCompanionBoundaryValue_zero
attribute [local simp] crouzeixPolynomialScalarCompanionDeriv_zero
attribute [local simp] crouzeixPolynomialScalarCompanionRegularized_zero
attribute [local simp] crouzeixPolynomialScalarCompanion_zero
attribute [local simp] mem_numericalRange


attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_carrier
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam_deriv
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_closure_carrier
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_frontier_carrier
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam_outwardNormal
attribute [local simp] SmoothJordanDomain.reverseOrientation_hasMergelyanPolynomialApproximation_iff
attribute [local simp] SmoothJordanDomain.canonicalOrientation_hasMergelyanPolynomialApproximation_iff

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Interval Real
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) (Omega : ℕ → SmoothJordanDomain) (K : ℕ → Set ℂ)
    (hanti : Antitone K) (hcompact : ∀ n, IsCompact (K n))
    (hnonempty : ∀ n, (K n).Nonempty)
    (hinter : (⋂ n, K n) = closure (numericalRange A))
    (hK : ∀ n, K n = closure (Omega n).carrier)
    (hOmega : ∀ n, closure (numericalRange A) ⊆ (Omega n).carrier)
    (hsupport : ∀ (n : ℕ) (t : ℝ),
      t ∈ Ioc (0 : ℝ) (2 * Real.pi) →
      ∀ w ∈ numericalRange A,
        ((starRingEnd ℂ) (-I * deriv (Omega n).boundaryParam t) *
          (w - (Omega n).boundaryParam t)).re ≤ 0)
    (happrox : ∀ (p : Polynomial ℂ) (n : ℕ),
      ∃ r : ℕ → Polynomial ℂ,
        ∀ (j : ℕ) (z : ℂ), z ∈ K n →
          ‖Polynomial.eval z (r j) -
            crouzeixPolynomialScalarCompanionClosedExtension
              (Omega n) p z‖ ≤ 1 / ((j : ℝ) + 1))
    (hPlemelj : ∀ (p : Polynomial ℂ) (n : ℕ),
      crouzeixAuxiliaryOperator A (Omega n)
          (crouzeixPolynomialScalarCompanionClosedExtension (Omega n) p) =
        crouzeixPolynomialAuxiliaryOperator A (Omega n) p) :
    IsKPolynomialSpectralSet A (1 + Real.sqrt 2)
      (closure (numericalRange A)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · let _ := hE
    constructor
    · exact spectrum_subset_closure_numericalRange A
    · intro p
      have hzero : Polynomial.aeval A p = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg 2))
        (polynomialSupNorm_nonneg p (closure (numericalRange A)))
  · let _ := hE
    obtain ⟨x, hx⟩ : (Metric.sphere (0 : E) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hxnorm : ‖x‖ = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hx
      exact hx
    let c : ℂ := ⟪x, A x⟫_ℂ
    have hcW : c ∈ numericalRange A :=
      (mem_numericalRange A c).mpr ⟨x, hxnorm, rfl⟩
    have horiented : ∀ n, c ∈ (Omega n).carrier ∧ ∀ t : ℝ,
        ((starRingEnd ℂ) (-I * deriv (Omega n).boundaryParam t) *
          (c - (Omega n).boundaryParam t)).re ≤ 0 := by
      intro n
      refine ⟨hOmega n (subset_closure hcW), ?_⟩
      apply canonicalNormal_support_all_of_Ioc
      intro t ht
      exact hsupport n t ht c hcW
    have hmass : ∀ n,
        contourIntegral (resolvent A) (Omega n).boundaryParam =
          (2 * (Real.pi : ℂ) * I) • (1 : E →L[ℂ] E) := by
      intro n
      exact
        contourIntegral_resolvent_eq_two_pi_I_smul_one_of_oriented_convex_carrier
          A (Omega n) c (horiented n).1 (horiented n).2 (hOmega n)
    have hCauchyP : ∀ (p : Polynomial ℂ) (n : ℕ),
        Polynomial.aeval A p =
          (2 * (Real.pi : ℂ) * I)⁻¹ •
            contourIntegral
              (fun z => Polynomial.eval z p • resolvent A z)
              (Omega n).boundaryParam := by
      intro p n
      exact polynomial_aeval_eq_normalized_contourIntegral_of_resolvent_mass
        A (Omega n) (hOmega n) (hmass n) p
    apply
      crouzeix_palencia_of_smoothJordan_exhaustion_cauchy_support_tendsto_polynomial_companions
        A Omega K hanti hcompact hnonempty hinter
    · intro n
      rw [hK n]
      exact frontier_subset_closure
    · exact hOmega
    · exact hCauchyP
    · exact hsupport
    · intro p n
      have hkernel : ∀ z ∈ (Omega n).carrier,
          crouzeixScalarCauchyKernel (Omega n) z = 1 :=
        crouzeixScalarCauchyKernel_eq_one_of_oriented_carrier
          (Omega n) c (horiented n).1 (horiented n).2
      have hphase : CrouzeixBoundaryPhaseContractive (Omega n) p :=
        crouzeixBoundaryPhaseContractive_of_oriented_carrier_point
          (Omega n) c (horiented n).1 (horiented n).2 p
      obtain ⟨r, hr⟩ := happrox p n
      have hr' : ∀ (j : ℕ) (z : ℂ), z ∈ closure (Omega n).carrier →
          ‖Polynomial.eval z (r j) -
            crouzeixPolynomialScalarCompanionClosedExtension
              (Omega n) p z‖ ≤ 1 / ((j : ℝ) + 1) := by
        intro j z hz
        apply hr j z
        rwa [hK n]
      obtain ⟨g, q, hgcont, hgbound, hqapprox, hgaux⟩ :=
        exists_continuous_scalarCompanion_approximation_of_boundaryPhaseTransform_radial
          A (Omega n) p hkernel hphase r hr' (hPlemelj p n)
      have hboundaryApprox : ∀ (j : ℕ) (t : ℝ),
          t ∈ Icc (0 : ℝ) (2 * Real.pi) →
          ‖Polynomial.eval ((Omega n).boundaryParam t) (q j) -
            g ((Omega n).boundaryParam t)‖ ≤ 1 / ((j : ℝ) + 1) := by
        intro j t _ht
        apply hqapprox j
        apply frontier_subset_closure
        rw [← (Omega n).boundaryParam_range]
        exact mem_range_self t
      have hlim :=
        tendsto_aeval_to_crouzeixAuxiliaryOperator_of_boundary_approximation
          A (Omega n) g q (hOmega n) hgcont
            (fun j => hCauchyP (q j) n) hboundaryApprox
      have hlim' : Tendsto (fun j => Polynomial.aeval A (q j)) atTop
          (nhds (crouzeixPolynomialAuxiliaryOperator A (Omega n) p)) := by
        simpa only [hgaux] using hlim
      apply exists_tendsto_polynomial_companions_of_uniform_approximation
        A (K n) (polynomialSupNorm p (K n))
          (polynomialSupNorm_nonneg p (K n)) g ?_
          (crouzeixPolynomialAuxiliaryOperator A (Omega n) p) ?_ q ?_ hlim'
      · intro z hz
        have hgb := hgbound z (by rwa [← hK n])
        simpa only [hK n] using hgb
      · intro hm
        have hpzero : p = 0 :=
          polynomial_eq_zero_of_polynomialSupNorm_eq_zero p (hcompact n)
            ((Omega n).frontier_infinite.mono (by
              rw [hK n]
              exact frontier_subset_closure)) hm
        subst p
        calc
          crouzeixPolynomialAuxiliaryOperator A (Omega n) 0 =
              crouzeixPolynomialAuxiliaryOperator A (Omega n)
                (0 • (1 : Polynomial ℂ)) := by rw [zero_smul]
          _ = star (0 : ℂ) •
              crouzeixPolynomialAuxiliaryOperator A (Omega n) 1 :=
            crouzeixPolynomialAuxiliaryOperator_smul A (Omega n) 0 1
          _ = 0 := by simp only [star_zero, zero_smul]
      · intro j z hz
        apply hqapprox j z
        rwa [← hK n]
