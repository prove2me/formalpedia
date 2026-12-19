-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.lamRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T04:10:41.700852+00:00
-- url     : https://prove2.me/submissions/d12ee286-86ee-467e-811a-c6fede2d1d47

import Definitions.hex_a9.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_Full
import Definitions.hex_ac.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_CutRep
import Definitions.hex_30.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_ContinuousLeviUnipotentPath
import Definitions.hex_8d.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_UnipMemIff
import Definitions.hex_7f.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_PairFacts
import Definitions.hex_47.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_UnipotentBlockMatrices_ClosedKernelMinors_LocFin
import Definitions.hex_8a.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_TruncEq
import Definitions.hex_f9.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ChebyshevNormEstimates_HeckeP
import Definitions.hex_11.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_BorelHeckeBounds_HeckeShiftSums_LamRep
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_27.hex_f9.Thm_GlobalTheory_AutomorphicL2Unitary_quasiMeasurePreserving_mk
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_98.hex_e4.Thm_GroundTheory_Automorphic_BanachRep_comp_apply
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_d7.hex_b4.Thm_UpperTheory_V_Z_IntegralApplyAeEq_cutLaws
import Theorems.hex_37.hex_01.Thm_UpperTheory_V_Z_IntegralApplyAeEq_truncEq
import Theorems.hex_04.hex_a8.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_ctKv
import Theorems.hex_8b.hex_dd.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_ctRep
import Theorems.hex_f3.hex_1b.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_cutRep
import Theorems.hex_3f.hex_94.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_locFin
import Theorems.hex_ca.hex_f2.Thm_UpperTheory_V_Z_InvariantSubmoduleMonicPolynomial_pairFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.BanachRep.comp_apply


section
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.K
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
private theorem fix_of {H V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (J : V →L[ℂ] H) (P : H →L[ℂ] H)
    (h1 : IsSelfAdjoint P) (h2 : P ∘L P = P) (h3 : ∀ h, P h = 0 → ∀ u, ⟪J u, h⟫_ℂ = 0) :
    (∀ u, P (J u) = J u) ∧ ∀ h, ContinuousLinearMap.adjoint J (P h) = ContinuousLinearMap.adjoint J h := by
  have a : ∀ u, P (J u) = J u := fun u => by
    have k : P (J u - P (J u)) = 0 := by
      rw [map_sub, sub_eq_zero]; exact (DFunLike.congr_fun h2 (J u)).symm
    have e : ⟪J u - P (J u), J u - P (J u)⟫_ℂ = 0 := by
      rw [inner_sub_left, h3 _ k, h1.isSymmetric.apply_clm, k, inner_zero_right, sub_zero]
    exact (sub_eq_zero.1 (inner_self_eq_zero.1 e)).symm
  refine ⟨a, fun h => ext_inner_left ℂ fun u => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← h1.isSymmetric.apply_clm, a]
private theorem cut_van {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V]
    (T : ℝ) (u : L V) : ∀ᵐ x : ℝ, x ≤ T → cut V (Ioi T) u x = 0 := by
  have c := cutLaws (V := V) (Ioi T) (Ioi T) measurableSet_Ioi measurableSet_Ioi
  have e : cut V (Ioi T) (cut V (Ioi T) u) = cut V (Ioi T) u := by
    have := DFunLike.congr_fun c.1 u
    rwa [inter_self] at this
  filter_upwards [(c.2.2.2.2.2.2.2.1 _).1 e] with x hx h
  exact hx (not_lt.2 h)
private theorem th_hi_add {K : Type} [Field K] [NumberField K] (T : ℝ) (F F₁ F₂ : G1 K (2 + 2) → ℂ)
    (h : ∀ z, F z = F₁ z + F₂ z) (x : G1 K (2 + 2)) : th (hi T F) x = th (hi T F₁) x + th (hi T F₂) x := by
  have fin : ∀ G : G1 K (2 + 2) → ℂ,
      (Function.support fun q : Cos K => hi T G ((q.out : G1 K (2 + 2)) * x)).Finite := fun G => by
    refine (locFin {x} T isCompact_singleton).subset fun q hq => ⟨x, rfl, ?_⟩
    have h1 : ((q.out : G1 K (2 + 2)) * x) ∈ {z : G1 K (2 + 2) | T < HH z} :=
      Set.mem_of_indicator_ne_zero (f := G) hq
    exact le_of_lt h1
  unfold th
  rw [← finsum_add_distrib (fin F₁) (fin F₂)]
  refine finsum_congr fun q => ?_
  have : F = F₁ + F₂ := funext h
  subst this
  unfold hi
  rw [Set.indicator_add']
  rfl
end

set_option autoImplicit false
open MeasureTheory NumberField Set Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial UpperTheory.V.Z.IntegralApplyAeEq UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.K
open scoped ENNReal NumberField.AdeleRing InnerProductSpace ComplexConjugate
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution :
    ForAllC fun K _ _ μ _ _ _ _ _ D _ _ A A' => ∀ (P Λ : L2 μ →L[ℂ] L2 μ) (T : ℝ), IsOrthogonalProjectionTwoLines A.J A'.J P → 0 ≤ T → IsTrunc A.J A'.J T Λ →
      Λ ∘L P = P ∘L Λ ∧ (∀ w : L2 μ, ∀ᵐ y ∂μ, Om T y → (Λ w : RightCosetSpace (Gam K (2 + 2)) → ℂ) (mk (Gam K (2 + 2)) y) =
        (w : RightCosetSpace (Gam K (2 + 2)) → ℂ) (mk (Gam K (2 + 2)) y)) ∧
      ∀ a : CC K (2 + 2), D.Hecke a → ∀ φ, P φ = φ → Reps μ (Λ (Rop μ a φ)) (lam T (rc μ a φ)) := by
  intro K _ _ _ μ _ μ₂ _ τ₁ τ₂ hp D d d' A A' P Λ T hP hT hΛ
  have hp' : Pair μ₂ τ₂ τ₁ := ⟨hp.irr₂, hp.irr₁, hp.orth.symm⟩
  have hc := (pairFacts K μ μ₂ τ₁ τ₂ hp D d d' A A').2
  have ho : ∀ u v, ⟪A.J (cut (Eu d) (Ioi T) u), A'.J (cut (Eu d') (Ioi T) v)⟫_ℂ = 0 := fun u v => by
    refine hc T _ _ (cut_van T u) ?_
    filter_upwards [cut_van T v] with x hx h
    exact hx (by linarith)
  have hL := (truncEq A.J A'.J T Λ ho).1 hΛ
  have hv : ∀ w, Λ w = w - A.J (cut (Eu d) (Ioi T) (Jd A.J w)) - A'.J (cut (Eu d') (Ioi T) (Jd A'.J w)) := fun w => by
    rw [hL]; rfl
  have hae : ∀ w : L2 μ, ∀ᵐ y ∂μ, (Λ w : RightCosetSpace (Gam K (2 + 2)) → ℂ) (mk (Gam K (2 + 2)) y) =
      (w : RightCosetSpace (Gam K (2 + 2)) → ℂ) (mk (Gam K (2 + 2)) y) -
      (A.J (cut (Eu d) (Ioi T) (Jd A.J w)) : RightCosetSpace (Gam K (2 + 2)) → ℂ) (mk (Gam K (2 + 2)) y) -
      (A'.J (cut (Eu d') (Ioi T) (Jd A'.J w)) : RightCosetSpace (Gam K (2 + 2)) → ℂ) (mk (Gam K (2 + 2)) y) := fun w => by
    rw [hv w]
    filter_upwards [(quasiMeasurePreserving_mk (Gam K (2 + 2)) μ).ae (Lp.coeFn_sub
        (w - A.J (cut (Eu d) (Ioi T) (Jd A.J w))) (A'.J (cut (Eu d') (Ioi T) (Jd A'.J w)))),
      (quasiMeasurePreserving_mk (Gam K (2 + 2)) μ).ae (Lp.coeFn_sub w (A.J (cut (Eu d) (Ioi T) (Jd A.J w))))] with y e1 e2
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply]
  obtain ⟨f1, g1⟩ := fix_of A.J.toContinuousLinearMap P hP.1 hP.2.1 fun h hh => ((hP.2.2 h).1 hh).1
  obtain ⟨f2, g2⟩ := fix_of A'.J.toContinuousLinearMap P hP.1 hP.2.1 fun h hh => ((hP.2.2 h).1 hh).2
  have c1 := cutRep K μ μ₂ τ₁ τ₂ hp D d d' A A' T
  have c2 := cutRep K μ μ₂ τ₂ τ₁ hp' D d' d A' A T
  refine ⟨ContinuousLinearMap.ext fun h => ?_, fun w => ?_, fun a ha φ hφ => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv, hv, map_sub, map_sub]
    have a1 := f1 (cut (Eu d) (Ioi T) (Jd A.J h))
    have a2 := f2 (cut (Eu d') (Ioi T) (Jd A'.J h))
    have b1 : Jd A.J (P h) = Jd A.J h := g1 h
    have b2 : Jd A'.J (P h) = Jd A'.J h := g2 h
    rw [LinearIsometry.coe_toContinuousLinearMap] at a1 a2
    rw [a1, a2, b1, b2]
  · filter_upwards [hae w, (c1 (Jd A.J w)).1, (c2 (Jd A'.J w)).1] with y e e1 e2 hy
    rw [e, e1 hy, e2 hy, sub_zero, sub_zero]
  · obtain ⟨C, hC⟩ := ctRep K μ μ₂ τ₁ τ₂ hp D d d' A A' a P hP ha
    obtain ⟨U, U', hU, hU', -, r1, r2, hct⟩ := hC φ hφ
    filter_upwards [hae (Rop μ a φ), (c1 _).2 U hU r1, (c2 _).2 U' hU' r2, ((ctKv μ a).2 φ).2.1] with y e e1 e2 e3
    rw [e, e1, e2, e3, lam, th_hi_add T _ _ _ hct, sub_sub]
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
