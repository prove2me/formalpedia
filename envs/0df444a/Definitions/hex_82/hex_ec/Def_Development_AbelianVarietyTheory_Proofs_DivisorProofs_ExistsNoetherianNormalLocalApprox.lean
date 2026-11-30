-- Prove2me | Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:32.615057+00:00
-- url     : https://prove2.me/theorems/82ec19a6-55ca-4918-ae56-22e9cef40fff
-- title:
--   Exists Noetherian Normal Local Approx
-- statement:
--   Definitions and structural lemmas for Exists Noetherian Normal Local Approx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNoetherianNormalLocalApprox.lean

import Mathlib
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
namespace GlobalTheory.NormalApprox
variable {T : Type} [CommRing T]
abbrev gen (S : Finset T) : Subalgebra ℤ T := Algebra.adjoin ℤ (S : Set T)
def norm [IsDomain T] (S : Finset T) : Subring T where
  carrier := {x | IsIntegral (gen S) x ∧ ∃ s ∈ gen S, s ≠ 0 ∧ s * x ∈ gen S}
  mul_mem' := by
    rintro x y ⟨hx, s, hs, hs0, hsx⟩ ⟨hy, t, ht, ht0, hty⟩
    refine ⟨hx.mul hy, s * t, mul_mem hs ht, mul_ne_zero hs0 ht0, ?_⟩
    have e : s * t * (x * y) = (s * x) * (t * y) := by ring
    rw [e]; exact mul_mem hsx hty
  one_mem' := ⟨isIntegral_one, 1, one_mem _, one_ne_zero, by rw [mul_one]; exact one_mem _⟩
  add_mem' := by
    rintro x y ⟨hx, s, hs, hs0, hsx⟩ ⟨hy, t, ht, ht0, hty⟩
    refine ⟨hx.add hy, s * t, mul_mem hs ht, mul_ne_zero hs0 ht0, ?_⟩
    have e : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
    rw [e]; exact add_mem (mul_mem ht hsx) (mul_mem hs hty)
  zero_mem' := ⟨isIntegral_zero, 1, one_mem _, one_ne_zero, by rw [mul_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro x ⟨hx, s, hs, hs0, hsx⟩
    refine ⟨hx.neg, s, hs, hs0, ?_⟩
    rw [mul_neg]; exact neg_mem hsx
end GlobalTheory.NormalApprox
namespace GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T]
section Equiv
variable (S : Finset T)
instance : Algebra.FiniteType ℤ (gen S) := (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
noncomputable def toFrac : FractionRing (gen S) →ₐ[gen S] FractionRing T :=
  IsFractionRing.liftAlgHom (g := Algebra.ofId (gen S) (FractionRing T))
    (by
    change Function.Injective (algebraMap (gen S) (FractionRing T))
    rw [IsScalarTower.algebraMap_eq (gen S) T (FractionRing T)]
    exact (IsFractionRing.injective T (FractionRing T)).comp Subtype.val_injective)
end Equiv
end GlobalTheory.NormalApprox
namespace GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T] (S : Finset T)
theorem toFrac_mk' (a : gen S) (s : nonZeroDivisors (gen S)) :
    toFrac S (IsLocalization.mk' (FractionRing (gen S)) a s) =
      algebraMap T (FractionRing T) a / algebraMap T (FractionRing T) (s : gen S) := by
  simp [toFrac, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_mk']
  rfl
theorem map_norm_eq [IsIntegrallyClosed T] :
    (norm S).map (algebraMap T (FractionRing T)) =
      ((toFrac S).comp (integralClosure (gen S) (FractionRing (gen S))).val).range.toSubring := by
  ext y
  simp only [Subring.mem_map, Subalgebra.mem_toSubring, AlgHom.mem_range]
  constructor
  · rintro ⟨x, ⟨hx, s, hs, hs0, hsx⟩, rfl⟩
    have hs0' : (⟨s, hs⟩ : gen S) ≠ 0 := fun h => hs0 (congrArg Subtype.val h)
    let k := IsLocalization.mk' (FractionRing (gen S)) (⟨s * x, hsx⟩ : gen S)
      (⟨⟨s, hs⟩, mem_nonZeroDivisors_of_ne_zero hs0'⟩ : nonZeroDivisors (gen S))
    have hsF : algebraMap T (FractionRing T) s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective T (FractionRing T))).mpr hs0
    have hk : toFrac S k = algebraMap T (FractionRing T) x := by
      rw [toFrac_mk']
      change algebraMap T (FractionRing T) (s * x) / algebraMap T (FractionRing T) s = _
      rw [map_mul]
      field_simp
    refine ⟨⟨k, ?_⟩, hk⟩
    change IsIntegral (gen S) k
    rw [← isIntegral_algHom_iff (toFrac S) (toFrac S).toRingHom.injective, hk]
    exact hx.map (IsScalarTower.toAlgHom (gen S) T (FractionRing T))
  · rintro ⟨⟨c, hc⟩, rfl⟩
    have hi : IsIntegral (gen S) (toFrac S c) :=
      (isIntegral_algHom_iff _ (toFrac S).toRingHom.injective).mpr hc
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := T) hi.tower_top
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (gen S)) c
    have hs0 : ((s : gen S) : T) ≠ 0 := fun h => nonZeroDivisors.ne_zero s.2 (Subtype.ext h)
    have hsF : algebraMap T (FractionRing T) ((s : gen S) : T) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective T (FractionRing T))).mpr hs0
    refine ⟨t, ⟨?_, (s : gen S), (s : gen S).2, hs0, ?_⟩, ht⟩
    · rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (gen S) T (FractionRing T))
        (IsFractionRing.injective T _)]
      change IsIntegral _ (algebraMap T (FractionRing T) t)
      rw [ht]; exact hi
    · have e : ((s : gen S) : T) * t = (a : T) := by
        apply IsFractionRing.injective T (FractionRing T)
        rw [map_mul, ht]
        change _ * toFrac S (IsLocalization.mk' (FractionRing (gen S)) a s) = _
        rw [toFrac_mk']
        field_simp
      rw [e]; exact a.2
noncomputable def normEquiv [IsIntegrallyClosed T] :
    norm S ≃+* integralClosure (gen S) (FractionRing (gen S)) :=
  ((norm S).equivMapOfInjective _ (IsFractionRing.injective T (FractionRing T))).trans
    ((RingEquiv.subringCongr (map_norm_eq S)).trans
      (AlgEquiv.ofInjective _ (fun _ _ h => Subtype.ext ((toFrac S).toRingHom.injective h))).symm.toRingEquiv)
end GlobalTheory.NormalApprox
namespace GlobalTheory.NormalApprox
variable {T : Type} [CommRing T] [IsDomain T]
def loc (S : Finset T) : Subring T where
  carrier := {x | ∃ s ∈ norm S, IsUnit s ∧ s * x ∈ norm S}
  mul_mem' := by
    rintro x y ⟨s, hs, hsu, hsx⟩ ⟨t, ht, htu, hty⟩
    refine ⟨s * t, mul_mem hs ht, hsu.mul htu, ?_⟩
    have e : s * t * (x * y) = (s * x) * (t * y) := by ring
    rw [e]; exact mul_mem hsx hty
  one_mem' := ⟨1, one_mem _, isUnit_one, by rw [mul_one]; exact one_mem _⟩
  add_mem' := by
    rintro x y ⟨s, hs, hsu, hsx⟩ ⟨t, ht, htu, hty⟩
    refine ⟨s * t, mul_mem hs ht, hsu.mul htu, ?_⟩
    have e : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
    rw [e]; exact add_mem (mul_mem ht hsx) (mul_mem hs hty)
  zero_mem' := ⟨1, one_mem _, isUnit_one, by rw [mul_zero]; exact zero_mem _⟩
  neg_mem' := by
    rintro x ⟨s, hs, hsu, hsx⟩
    exact ⟨s, hs, hsu, by rw [mul_neg]; exact neg_mem hsx⟩
theorem norm_le_loc (S : Finset T) : norm S ≤ loc S :=
  fun x hx => ⟨1, one_mem _, isUnit_one, by rw [one_mul]; exact hx⟩
def unitsIn (S : Finset T) : Submonoid (norm S) :=
  (IsUnit.submonoid T).comap (norm S).subtype
instance (S : Finset T) : Algebra (norm S) (loc S) := (Subring.inclusion (norm_le_loc S)).toAlgebra
end GlobalTheory.NormalApprox
namespace GlobalTheory.NormalApprox
end GlobalTheory.NormalApprox


