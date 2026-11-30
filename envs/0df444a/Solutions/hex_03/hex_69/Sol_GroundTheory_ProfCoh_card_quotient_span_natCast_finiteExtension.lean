-- Prove2me | solution 1 for GroundTheory.ProfCoh.card_quotient_span_natCast_finiteExtension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:35:20.483434+00:00
-- url     : https://prove2.me/submissions/f7cf7aa5-6cdc-4b6b-928a-95f1d15b540f

import Mathlib
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_69.hex_93.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCount
import Theorems.hex_01.hex_61.Thm_GroundTheory_LocalField_finrank_integer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.LocalField ValuativeRel
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [ValuativeExtension K L] [FiniteDimensional K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (m : ℕ) :
    Nat.card (𝒪[L] ⧸ Ideal.span {(m : 𝒪[L])}) =
      Nat.card (𝒪[K] ⧸ Ideal.span {(m : 𝒪[K])}) ^ Module.finrank K L := by
  classical
  let ι := Module.Free.ChooseBasisIndex 𝒪[K] 𝒪[L]
  let b : Module.Basis ι 𝒪[K] 𝒪[L] := Module.Free.chooseBasis 𝒪[K] 𝒪[L]
  let I : Ideal 𝒪[K] := Ideal.span {(m : 𝒪[K])}
  let ψ : 𝒪[L] →ₗ[𝒪[K]] (ι → 𝒪[K] ⧸ I) :=
    LinearMap.pi fun i => I.mkQ ∘ₗ (LinearMap.proj i ∘ₗ b.equivFun.toLinearMap)
  have hψ : ∀ x i, ψ x i = Submodule.Quotient.mk (b.equivFun x i) := fun _ _ => rfl
  have hsmul : ∀ y : 𝒪[L], (m : 𝒪[K]) • y = (m : 𝒪[L]) * y := fun y => by
    rw [Algebra.smul_def, map_natCast]
  have hsurj : Function.Surjective ψ := by
    intro v
    refine ⟨b.equivFun.symm fun i => Quotient.out (v i), ?_⟩
    funext i
    rw [hψ, LinearEquiv.apply_symm_apply]
    exact Quotient.out_eq (v i)
  have hker : LinearMap.ker ψ = (Ideal.span {(m : 𝒪[L])}).restrictScalars 𝒪[K] := by
    ext x
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Ideal.mem_span_singleton']
    constructor
    · intro hx
      have hc : ∀ i, ∃ c : 𝒪[K], c * (m : 𝒪[K]) = b.equivFun x i := fun i => by
        have := congrFun hx i
        rw [hψ, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at this
        exact Ideal.mem_span_singleton'.1 this
      choose c hc using hc
      refine ⟨b.equivFun.symm c, ?_⟩
      rw [mul_comm, ← hsmul]
      apply b.equivFun.injective
      rw [map_smul, LinearEquiv.apply_symm_apply]
      funext i
      rw [Pi.smul_apply, smul_eq_mul, ← hc i, mul_comm]
    · rintro ⟨a, rfl⟩
      funext i
      rw [hψ, Pi.zero_apply, Submodule.Quotient.mk_eq_zero, mul_comm, ← hsmul, map_smul,
        Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have e1 : (𝒪[L] ⧸ (Ideal.span {(m : 𝒪[L])}).restrictScalars 𝒪[K]) ≃ₗ[𝒪[K]] (ι → 𝒪[K] ⧸ I) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (ψ.quotKerEquivOfSurjective hsurj)
  have e2 := Submodule.Quotient.restrictScalarsEquiv 𝒪[K] (Ideal.span {(m : 𝒪[L])})
  rw [← Nat.card_congr e2.toEquiv, Nat.card_congr e1.toEquiv, Nat.card_fun,
    ← Module.finrank_eq_nat_card_basis b, finrank_integer]
end GroundTheory.ProfCoh
