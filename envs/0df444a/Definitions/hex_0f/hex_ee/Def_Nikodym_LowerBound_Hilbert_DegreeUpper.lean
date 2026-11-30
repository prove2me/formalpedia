-- Prove2me | Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
-- name    : Nikodym_LowerBound_Hilbert_DegreeUpper
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:32:06.714992+00:00
-- url     : https://prove2.me/theorems/0feef136-3fb1-42ab-be75-dd31367eb2ba
-- title:
--   Degree Upper
-- statement:
--   Definitions and structural lemmas for Degree Upper, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/DegreeUpper.lean

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_28.hex_9a.Thm_Nikodym_LowerBound_algebraMap_C_eq_mk

set_option autoImplicit true
namespace Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
section Generic
end Generic
section FractionRing
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
  [Algebra (FractionRing S) (FractionRing R)] [IsScalarTower S (FractionRing S) (FractionRing R)]
end FractionRing
section PointIdeal
variable {K : Type*} [Field K] {k : ℕ}
end PointIdeal
section Coordinates
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R] {ι : Type*} [Fintype ι]
  {r : ι → R} (hli : LinearIndependent S r) {c : S}
  (hc : ∀ x : R, c • x ∈ Submodule.span S (Set.range r))
noncomputable def conductorCoord : R →ₗ[S] (ι →₀ S) :=
  (Module.Basis.span hli).repr.toLinearMap ∘ₗ
    (LinearMap.lsmul S R c).codRestrict (Submodule.span S (Set.range r)) hc
end Coordinates
section Pieces
variable {K : Type*} [Field K] {n : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
end Pieces
section Setting
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
set_option synthInstance.maxHeartbeats 80000 in
-- synthesizing `Module (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)` from the `Algebra`
-- instance first explores `Submodule.Quotient.module'` and needs about `40000` heartbeats
/-- Node A08: in the shared setting, the scalar `C a ∈ S` acts on `R` as `a ∈ K`. -/
theorem C_smul_eq_smul [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    (a : K) (x : MvPolynomial (Fin n) K ⧸ J) : (C a : MvPolynomial (Fin s) K) • x = a • x := by
  rw [Algebra.smul_def, algebraMap_C_eq_mk halg, ← MvPolynomial.algebraMap_eq,
    Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def]
end Setting
section Upper
variable {K : Type*} [Field K] {n k : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin (k + 1) → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra
set_option synthInstance.maxHeartbeats 200000 in
-- see the comment on `sum_choose_le_homHilbert`
/-- Node A08: the `Frac S`-module structure of `Frac R` coming from `FractionRing.liftAlgebra`,
as a shortcut instance: the generic search for `Module (Frac S) (Frac R)` explores the quotient and
localization instances first and does not terminate in reasonable time. -/
noncomputable abbrev fracModule [J.IsPrime]
    [Algebra (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)]
    [FaithfulSMul (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)] :
    Module (FractionRing (MvPolynomial (Fin (k + 1)) K))
      (FractionRing (MvPolynomial (Fin n) K ⧸ J)) :=
  Algebra.toModule
attribute [local instance] fracModule
set_option synthInstance.maxHeartbeats 80000 in
-- synthesizing `Module (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)` from the
-- `Algebra` instance first explores `Submodule.Quotient.module'` and needs about `40000` heartbeats
/-- Node A08 (step 2): **the fiber map** `Φ : R →ₗ[K] (Fin Δ → T ⧸ 𝔪ₐ ^ (t + 1))`,
`Φ F i := (dehom of the i-th coordinate of c • F) mod 𝔪ₐ ^ (t + 1)`, where `T = K[y₁, …, y_k]`
and `dehom : S → T` is the substitution `Y₀ ↦ 1`. -/
noncomputable def fiberMap [Algebra (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J}
    (hli : LinearIndependent (MvPolynomial (Fin (k + 1)) K) r) {c : MvPolynomial (Fin (k + 1)) K}
    (hc : ∀ x : MvPolynomial (Fin n) K ⧸ J,
      c • x ∈ Submodule.span (MvPolynomial (Fin (k + 1)) K) (Set.range r))
    (a : Fin k → K) (t : ℕ) :
    (MvPolynomial (Fin n) K ⧸ J) →ₗ[K]
      (Fin Δ → MvPolynomial (Fin k) K ⧸ pointIdeal a ^ (t + 1)) where
  toFun x i := Ideal.Quotient.mk _ (dehom (conductorCoord hli hc x i))
  map_add' x x' := by
    funext i
    rw [map_add, Finsupp.add_apply, map_add, map_add, Pi.add_apply]
  map_smul' b x := by
    funext i
    rw [RingHom.id_apply, Pi.smul_apply, ← C_smul_eq_smul halg, map_smul, Finsupp.smul_apply,
      smul_eq_mul, map_mul, dehom_C, map_mul, ← MvPolynomial.algebraMap_eq,
      Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def]
end Upper
section Main
variable {K : Type*} [Field K] {d : ℕ}
attribute [local instance] FractionRing.liftAlgebra fracModule
end Main
end Nikodym.LowerBound


