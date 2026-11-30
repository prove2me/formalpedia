-- Prove2me | solution 1 for GlobalTheory.Bauer.ef_eq_one_of_generate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:01:22.791139+00:00
-- url     : https://prove2.me/submissions/f4b973a2-c29d-4522-809d-571114d5df9b

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumberFieldPrimeZetaSumAddLogIsBigO
import Definitions.hex_83.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableInvAbsNormPrimesOfNotPrimeNorm
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Theorems.hex_0c.hex_d7.Thm_GlobalTheory_Bauer_stabilizer_fixes_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open Filter Topology Asymptotics
open scoped Pointwise
open GlobalTheory GlobalTheory.Bauer
namespace GlobalTheory.Bauer
theorem _root_.solution (K R M T : Type) [Field K] [NumberField K] [Field R] [NumberField R]
    [Field M] [NumberField M] [Field T] [NumberField T] [Algebra K R] [Algebra K M] [Algebra K T]
    [Algebra R T] [Algebra M T] [IsScalarTower K R T] [IsScalarTower K M T]
    (hgen : ∀ (N : Type) [Field N] [Algebra K N] (φ ψ : T →ₐ[K] N),
      (∀ x : R, φ (algebraMap R T x) = ψ (algebraMap R T x)) →
      (∀ x : M, φ (algebraMap M T x) = ψ (algebraMap M T x)) → φ = ψ)
    (Q : Ideal (𝓞 T)) [Q.IsPrime] (hQ : Q ≠ ⊥)
    (hR : (Q.under (𝓞 R)).ramificationIdx (𝓞 K) * (Q.under (𝓞 R)).inertiaDeg (𝓞 K) = 1)
    (hM : (Q.under (𝓞 M)).ramificationIdx (𝓞 K) * (Q.under (𝓞 M)).inertiaDeg (𝓞 K) = 1) :
    Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) = 1 := by
  let N := IntermediateField.normalClosure K T (AlgebraicClosure T)
  haveI : NumberField N := NumberField.of_module_finite K N
  haveI : IsGalois K N := IsGalois.normalClosure K T (AlgebraicClosure T)
  letI : Algebra R N := ((algebraMap T N).comp (algebraMap R T)).toAlgebra
  letI : Algebra M N := ((algebraMap T N).comp (algebraMap M T)).toAlgebra
  haveI : IsScalarTower R T N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower M T N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower K R N := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R T N, ← IsScalarTower.algebraMap_apply K R T,
      ← IsScalarTower.algebraMap_apply K T N]
  haveI : IsScalarTower K M N := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply M T N, ← IsScalarTower.algebraMap_apply K M T,
      ← IsScalarTower.algebraMap_apply K T N]
  obtain ⟨⟨P, hP, hPQ⟩⟩ := Q.nonempty_primesOver (S := 𝓞 N)
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hQ P
  have hQP : Q = P.under (𝓞 T) := hPQ.over
  rw [hQP, Ideal.under_under] at hR hM
  rw [hQP, ← stabilizer_fixes_iff K T N P hP0]
  rw [← stabilizer_fixes_iff K R N P hP0] at hR
  rw [← stabilizer_fixes_iff K M N P hP0] at hM
  intro σ hσ x
  have := hgen N ((σ : N →ₐ[K] N).comp (IsScalarTower.toAlgHom K T N))
    (IsScalarTower.toAlgHom K T N) (hR σ hσ) (hM σ hσ)
  exact DFunLike.congr_fun this x
end GlobalTheory.Bauer
