-- Prove2me | Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:42.268656+00:00
-- url     : https://prove2.me/theorems/4df1bbeb-8cdf-5977-a31f-13a2bc66cffd
-- title:
--   Alg Hom Lift Square Zero Of Formally Etale Away Depth
-- statement:
--   Definitions and structural lemmas for Alg Hom Lift Square Zero Of Formally Etale Away Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth.lean

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace GlobalTheory.SquareZeroLift
end GlobalTheory.SquareZeroLift
namespace GlobalTheory.SquareZeroLift
open RingTheory.Sequence
open scoped Pointwise
section
variable {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A]
  {S T : Type} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  (π : S →ₐ[R] T) (φ : A →ₐ[R] T)
def Lifts {C : Type} [CommRing C] [Algebra R C] (σ : S →ₐ[R] C) (α : A →ₐ[R] C) : Prop :=
  ∀ a s, π s = φ a → α a - σ s ∈ (RingHom.ker π).map σ
theorem Lifts.comp {C D : Type} [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]
    {σ : S →ₐ[R] C} {α : A →ₐ[R] C} (h : Lifts π φ σ α) (ρ : C →ₐ[R] D) :
    Lifts π φ (ρ.comp σ) (ρ.comp α) := by
  intro a s hs
  have h1 := Ideal.mem_map_of_mem ρ (h a s hs)
  rw [map_sub] at h1
  have h2 : Ideal.map ρ (Ideal.map σ (RingHom.ker π)) = Ideal.map (ρ.comp σ) (RingHom.ker π) := by
    exact Ideal.map_map (σ : S →+* C) (ρ : C →+* D) (I := RingHom.ker π)
  rw [h2] at h1
  simpa using h1
end
end GlobalTheory.SquareZeroLift
namespace GlobalTheory.SquareZeroLift
section
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
noncomputable def toAway (g : R) : S →ₐ[R] Localization.Away (algebraMap R S g) :=
  IsScalarTower.toAlgHom R S _
theorem isUnit_left (g h : R) :
    IsUnit (algebraMap S (Localization.Away (algebraMap R S (g * h))) (algebraMap R S g)) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (algebraMap R S (g * h)))
    (algebraMap R S (g * h))
  have e : algebraMap S (Localization.Away (algebraMap R S (g * h))) (algebraMap R S (g * h)) =
      algebraMap S _ (algebraMap R S g) * algebraMap S _ (algebraMap R S h) := by
    rw [map_mul, map_mul]
  rw [e] at this
  exact isUnit_of_mul_isUnit_left this
theorem isUnit_right (g h : R) :
    IsUnit (algebraMap S (Localization.Away (algebraMap R S (g * h))) (algebraMap R S h)) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (algebraMap R S (g * h)))
    (algebraMap R S (g * h))
  have e : algebraMap S (Localization.Away (algebraMap R S (g * h))) (algebraMap R S (g * h)) =
      algebraMap S _ (algebraMap R S g) * algebraMap S _ (algebraMap R S h) := by
    rw [map_mul, map_mul]
  rw [e] at this
  exact isUnit_of_mul_isUnit_right this
noncomputable def toMulLeft (g h : R) :
    Localization.Away (algebraMap R S g) →ₐ[R] Localization.Away (algebraMap R S (g * h)) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap R S g)) (f := toAway S (g * h))
    (fun y => by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      exact (isUnit_left S g h).pow n)
noncomputable def toMulRight (g h : R) :
    Localization.Away (algebraMap R S h) →ₐ[R] Localization.Away (algebraMap R S (g * h)) :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap R S h)) (f := toAway S (g * h))
    (fun y => by
      obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      exact (isUnit_right S g h).pow n)
end
end GlobalTheory.SquareZeroLift
namespace GlobalTheory.SquareZeroLift
open RingTheory.Sequence
end GlobalTheory.SquareZeroLift


