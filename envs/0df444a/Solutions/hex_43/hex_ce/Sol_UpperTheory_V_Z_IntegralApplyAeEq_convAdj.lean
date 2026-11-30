-- Prove2me | solution 1 for UpperTheory.V.Z.IntegralApplyAeEq.convAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:41.093481+00:00
-- url     : https://prove2.me/submissions/fa02fe11-593c-4913-afa8-d5e97dc6da20

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_d8.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ConvSpec
import Definitions.hex_96.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ConvAdj
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_ff.hex_6f.Thm_UpperTheory_V_Z_IntegralApplyAeEq_convSpec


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
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (κ : ℝ → V →L[ℂ] W), Ker κ → Ker (sharp κ) ∧ ContinuousLinearMap.adjoint (conv κ) = conv (sharp κ) ∧
      ∀ z : ℂ, symb (sharp κ) z = ContinuousLinearMap.adjoint (symb κ (-conj z)) := by
  intro V _ _ _ _ W _ _ _ _ κ hk
  have hs : Ker (sharp κ) := by
    refine ⟨(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := V) (F := W)).continuous.comp (hk.1.comp continuous_neg), ?_⟩
    exact (hk.2.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := fun A : V →L[ℂ] W => ContinuousLinearMap.adjoint A) (map_zero _)
  refine ⟨hs, ?_, fun z => ?_⟩
  · refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v u => ?_).symm
    rw [(convSpec _ hk u).2.2, (convSpec _ hs v).2.2, ← integral_inner (convSpec _ hk u).2.1, ← inner_conj_symm,
      ← integral_inner (convSpec _ hs v).2.1, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [inner_conj_symm]
    rw [L2.inner_def, L2.inner_def, ← integral_add_right_eq_self _ t]
    refine integral_congr_ae ?_
    have q := (measurePreserving_add_right volume t).quasiMeasurePreserving
    filter_upwards [q.ae ((sharp κ (-t)).coeFn_compLpL (sh W (-t) v)), q.ae (sh_ae W (-t) v), (κ t).coeFn_compLpL (sh V t u),
      sh_ae V t u] with x a b c d
    rw [a, b, c, d, add_neg_cancel_right, sharp, neg_neg, ContinuousLinearMap.adjoint_inner_left]
  · have hi : ∀ {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
        (k : ℝ → A →L[ℂ] B), Ker k → ∀ z : ℂ, Integrable fun t : ℝ => Complex.exp (z * t) • k t := fun k hk z =>
      (Continuous.smul (f := fun t : ℝ => Complex.exp (z * t)) (by fun_prop) hk.1).integrable_of_hasCompactSupport hk.2.smul_left
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v u => ?_
    rw [symb, symb, ContinuousLinearMap.integral_apply (hi _ hs _), ContinuousLinearMap.integral_apply (hi _ hk _),
      ← integral_inner ((hi _ hk _).apply_continuousLinearMap u), ← inner_conj_symm,
      ← integral_inner ((hi _ hs _).apply_continuousLinearMap v), ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ContinuousLinearMap.smul_apply, inner_smul_right, map_mul, inner_conj_symm, sharp, neg_neg,
      ContinuousLinearMap.adjoint_inner_left, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 2
    push_cast
    ring
end UpperTheory.V.Z.IntegralApplyAeEq
