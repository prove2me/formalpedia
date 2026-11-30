-- Prove2me | solution 1 for UpperTheory.V.Z.IntegralApplyAeEq.bandHS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:37:10.62714+00:00
-- url     : https://prove2.me/submissions/7d64d708-cd78-4a17-843c-b4ead449c1e2

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_3a.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ContAdj
import Definitions.hex_09.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_KvSpec
import Definitions.hex_bd.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ScalSpec
import Definitions.hex_78.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_SvSpec
import Definitions.hex_d2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ProjLaws
import Definitions.hex_b6.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_AvSpec
import Definitions.hex_20.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_BandHS
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_ee.hex_9a.Thm_UpperTheory_V_Z_IntegralApplyAeEq_avSpec
import Theorems.hex_8a.hex_3f.Thm_UpperTheory_V_Z_IntegralApplyAeEq_kp
import Theorems.hex_f8.hex_eb.Thm_UpperTheory_V_Z_IntegralApplyAeEq_kvSpec
import Theorems.hex_a4.hex_bc.Thm_UpperTheory_V_Z_IntegralApplyAeEq_scalSpec
import Theorems.hex_fe.hex_6d.Thm_UpperTheory_V_Z_IntegralApplyAeEq_svSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate
namespace UpperTheory.V.Z.IntegralApplyAeEq
theorem _root_.solution :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (M : Sc H V W) (X : H →L[ℂ] H) (κ : ℝ → V →L[ℂ] W), Ker κ → M.Carries X κ → ∀ (φ : ℝ → ℂ) (a b : ℝ), Continuous φ → HasCompactSupport φ → a ≤ b →
      IsHilbertSchmidt (X ∘L M.P (Ioc a b)) ∧ hsNorm (X ∘L M.P (Ioc a b)) ^ 2 = (b - a) * ∑ i, ‖kv κ (stdOrthonormalBasis ℂ V i)‖ ^ 2 ∧
      IsHilbertSchmidt (M.F.av φ ∘L M.P (Ioc a b)) ∧
      hsNorm (M.F.av φ ∘L M.P (Ioc a b)) ^ 2 = (b - a) * (Module.finrank ℂ V * ∫ x, ‖φ x‖ ^ 2) ∧
      trace (ContinuousLinearMap.adjoint (M.F.av φ ∘L M.P (Ioc a b)) ∘L (X ∘L M.P (Ioc a b))) =
        ∫ y in a..b, ∑ i, M.cor (fun x => φ (-x)) (stdOrthonormalBasis ℂ V i) (kv κ (stdOrthonormalBasis ℂ V i)) (2 * y) := by
  intro H _ _ _ V _ _ _ _ W _ _ _ _ M X κ hk hX φ a b h1 h2 hab
  have cU : ∀ (F : Flow H) (A : V →L[ℂ] H), Continuous fun y => F.U y ∘L A := fun F A =>
    continuous_clm_apply.2 fun e => F.cont (A e)
  let A : V →L[ℂ] H := (M.J'.toContinuousLinearEquiv : L W →L[ℂ] H) ∘L kv κ
  let A' : V →L[ℂ] H := (M.J.toContinuousLinearEquiv : L V →L[ℂ] H) ∘L sv V fun x => φ (-x)
  have pa : ∀ u, M.P (Ioc a b) (M.J u) = M.J (cut V (Ioc a b) u) := fun u => congrArg M.J (congrArg _ (M.J.symm_apply_apply u))
  obtain ⟨s1, s2, s3⟩ := scalSpec (V := V) φ h1 h2
  have hi : Integrable φ := h1.integrable_of_hasCompactSupport h2
  have y1 : ∀ u : L V, (X ∘L M.P (Ioc a b)) (M.J u) = ∫ y in Ioc a b, (M.F.U y ∘L A) (u y) := fun u => by
    obtain ⟨i1, i2⟩ := (kvSpec κ hk).2 a b u
    rw [ContinuousLinearMap.comp_apply, pa, hX, i2]
    refine ((M.J'.toContinuousLinearEquiv : L W →L[ℂ] H).integral_comp_comm i1).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun y => (M.hJ' y _).symm)
  have y2 : ∀ u : L V, (M.F.av φ ∘L M.P (Ioc a b)) (M.J u) = ∫ y in Ioc a b, (M.F.rev.U y ∘L A') (u y) := fun u => by
    obtain ⟨i1, i2⟩ := (kvSpec _ s1).2 a b u
    have c := ((avSpec (shF V)).2.2.2 φ hi).2.2.2.2 M.F (M.J.toContinuousLinearEquiv : L V →L[ℂ] H) fun t h => (M.hJ t h).symm
    have c' : ∀ v, M.F.av φ (M.J v) = M.J ((shF V).av φ v) := fun v => (DFunLike.congr_fun c v).symm
    rw [ContinuousLinearMap.comp_apply, pa, c', s2, i2]
    refine ((M.J.toContinuousLinearEquiv : L V →L[ℂ] H).integral_comp_comm i1).symm.trans ?_
    rw [s3]
    exact integral_congr_ae (Eventually.of_forall fun y => (M.hJ (-y) _).symm)
  obtain ⟨k1, k2, k3⟩ := kp M.J a b _ _ _ _ hab (cU M.F A) (cU M.F.rev A') y1 y2
  obtain ⟨k4, k5, -⟩ := kp M.J a b _ _ _ _ hab (cU M.F.rev A') (cU M.F.rev A') y2 y2
  refine ⟨k1, ?_, k4, ?_, ?_⟩
  · rw [k2]
    simp [M.F.norm, A]
  · rw [k5]
    have m2 : MemLp (fun x => φ (-x)) 2 volume :=
      (h1.comp continuous_neg).memLp_of_hasCompactSupport (h2.comp_homeomorph (Homeomorph.neg ℝ))
    have n : ∀ i, ‖(M.F.rev.U 0 ∘L A') (stdOrthonormalBasis ℂ V i)‖ ^ 2 = ∫ x, ‖φ x‖ ^ 2 := fun i => by
      show ‖M.F.rev.U 0 (M.J (sv V (fun x => φ (-x)) (stdOrthonormalBasis ℂ V i)))‖ ^ 2 = _
      rw [Flow.norm, M.J.norm_map, ((svSpec (V := V)).1 _ m2 _).2, (stdOrthonormalBasis ℂ V).orthonormal.1,
        integral_neg_eq_self fun x => ‖φ x‖ ^ 2]
      simp
    simp only [ContinuousLinearMap.comp_apply, Flow.norm] at n ⊢
    simp [n, mul_left_comm]
  · rw [k3]
    refine intervalIntegral.integral_congr fun y _ => Finset.sum_congr rfl fun i _ => ?_
    show ⟪M.F.U (-y) (M.J _), M.F.U y (M.J' _)⟫_ℂ = ⟪M.J _, M.F.U (2 * y) (M.J' _)⟫_ℂ
    rw [← (avSpec M.F).1, ContinuousLinearMap.adjoint_inner_left, ← M.F.add, two_mul]
    rfl
end UpperTheory.V.Z.IntegralApplyAeEq
