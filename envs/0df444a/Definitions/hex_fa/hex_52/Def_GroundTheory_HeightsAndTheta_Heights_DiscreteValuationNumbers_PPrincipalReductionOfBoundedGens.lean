-- Prove2me | Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
-- name    : GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:06:11.003228+00:00
-- url     : https://prove2.me/theorems/fa524af4-5a09-435e-b941-72645157189d
-- title:
--   PPrincipal Reduction Of Bounded Gens
-- statement:
--   Definitions and structural lemmas for PPrincipal Reduction Of Bounded Gens, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
namespace PrincipalReductionOfBoundedGens
section Relation
variable {S : Type*} [CommRing S]
end Relation
section Cone
variable {A : Type u} [CommRing A] [IsLocalRing A] (I : Ideal A)
def FibreCone : Type u :=
  reesAlgebra I ⧸ Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A)
noncomputable instance : CommRing (FibreCone I) :=
  inferInstanceAs (CommRing (reesAlgebra I ⧸ Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A)))
noncomputable instance : Algebra A (FibreCone I) :=
  inferInstanceAs (Algebra A (reesAlgebra I ⧸ Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A)))
instance [IsNoetherianRing A] : IsNoetherianRing (FibreCone I) :=
  inferInstanceAs (IsNoetherianRing (reesAlgebra I ⧸ Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A)))
noncomputable def toFC : reesAlgebra I →+* FibreCone I :=
  Ideal.Quotient.mk (Ideal.map (algebraMap A (reesAlgebra I)) (maximalIdeal A))
theorem algebraMap_fibreCone (r : A) :
    algebraMap A (FibreCone I) r = toFC I (algebraMap A (reesAlgebra I) r) := rfl
noncomputable def cls (n : ℕ) (x : A) : FibreCone I := by
  classical
  exact if h : x ∈ I ^ n then toFC I ⟨monomial n x, reesAlgebra.monomial_mem.2 h⟩ else 0
variable {I}
theorem cls_of_mem {n : ℕ} {x : A} (h : x ∈ I ^ n) :
    cls I n x = toFC I ⟨monomial n x, reesAlgebra.monomial_mem.2 h⟩ := by
  classical
  exact dif_pos h
theorem cls_add {n : ℕ} {x y : A} (hx : x ∈ I ^ n) (hy : y ∈ I ^ n) :
    cls I n (x + y) = cls I n x + cls I n y := by
  rw [cls_of_mem hx, cls_of_mem hy, cls_of_mem (Ideal.add_mem _ hx hy), ← map_add]
  congr 1
  apply Subtype.ext
  simp
theorem cls_zero (n : ℕ) : cls I n 0 = 0 := by
  rw [cls_of_mem (Ideal.zero_mem _)]
  convert map_zero (toFC I)
  exact (map_zero (monomial (R := A) n)).trans rfl
theorem cls_smul {n : ℕ} {x : A} (r : A) (hx : x ∈ I ^ n) :
    cls I n (r * x) = algebraMap A (FibreCone I) r * cls I n x := by
  rw [cls_of_mem hx, cls_of_mem (Ideal.mul_mem_left _ r hx), algebraMap_fibreCone, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [C_mul_monomial]
variable (I) in

def clsPreimage (n : ℕ) (T : Ideal (FibreCone I)) : Ideal A where
  carrier := {x | x ∈ I ^ n ∧ cls I n x ∈ T}
  add_mem' ha hb := ⟨Ideal.add_mem _ ha.1 hb.1, by rw [cls_add ha.1 hb.1]; exact T.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨Ideal.zero_mem _, by rw [cls_zero]; exact T.zero_mem⟩
  smul_mem' r x hx := ⟨Ideal.mul_mem_left _ r hx.1, by
    rw [smul_eq_mul, cls_smul r hx.1]; exact T.mul_mem_left _ hx.2⟩
end Cone
section Dimension
variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
end Dimension
section Reduction
variable {A : Type u} [CommRing A] [IsLocalRing A] {I : Ideal A}
variable [IsNoetherianRing A]
end Reduction
end PrincipalReductionOfBoundedGens
end GroundTheory.Heights₂.Heights.NumbersDVR


