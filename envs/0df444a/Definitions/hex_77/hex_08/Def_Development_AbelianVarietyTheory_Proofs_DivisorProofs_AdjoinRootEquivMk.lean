-- Prove2me | Definitions.hex_77.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootEquivMk
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootEquivMk
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:26.893133+00:00
-- url     : https://prove2.me/theorems/7708b3a9-51eb-5f19-97b9-786e1d877ad7
-- title:
--   Adjoin Root Equiv Mk
-- statement:
--   Definitions and structural lemmas for Adjoin Root Equiv Mk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootEquivMk.lean

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LKCent
section Equiv
variable {F : Type} [Field F] {B : Type} [Ring B] [Algebra F B]
def gen (γ : B) : Algebra.adjoin F ({γ} : Set B) := ⟨γ, Algebra.self_mem_adjoin_singleton F γ⟩
theorem aeval_gen (γ : B) (p : Polynomial F) :
    ((Polynomial.aeval (gen (F := F) γ) p : Algebra.adjoin F ({γ} : Set B)) : B) = Polynomial.aeval γ p :=
  Polynomial.aeval_subalgebra_coe p _ _
def adjoinRootEquiv (γ : B) : AdjoinRoot (minpoly F γ) ≃ₐ[F] Algebra.adjoin F ({γ} : Set B) :=
  AlgEquiv.ofBijective (AdjoinRoot.liftAlgHom (minpoly F γ) (Algebra.ofId F _) (gen γ) (by
      show Polynomial.aeval (gen γ) (minpoly F γ) = 0
      apply Subtype.ext
      rw [aeval_gen, minpoly.aeval]
      rfl)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a ha
      induction a using AdjoinRoot.induction_on with
      | ih p =>
        rw [AdjoinRoot.liftAlgHom_mk] at ha
        have h0 : Polynomial.aeval γ p = 0 := by
          have := congrArg Subtype.val ha
          rw [← aeval_gen (F := F) γ p]
          exact this
        exact (AdjoinRoot.mk_eq_zero).2 (minpoly.dvd F γ h0)
    · rintro ⟨y, hy⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨p, rfl⟩ := hy
      refine ⟨AdjoinRoot.mk _ p, ?_⟩
      rw [AdjoinRoot.liftAlgHom_mk]
      apply Subtype.ext
      exact aeval_gen γ p)
end Equiv
section Star
variable (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] {B : Type} [Ring B] [StarRing B]
  [Algebra F B] [Algebra k B] [IsScalarTower k F B] (γ : B)
def starL (hk : ∀ t : k, star (algebraMap k B t) = algebraMap k B t)
    (hs : ∀ x ∈ Algebra.adjoin F ({γ} : Set B), star x ∈ Algebra.adjoin F ({γ} : Set B)) :
    Algebra.adjoin F ({γ} : Set B) →ₐ[k] Algebra.adjoin F ({γ} : Set B) where
  toFun x := ⟨star (x : B), hs _ x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by
    have h := mul_comm (⟨star (y : B), hs _ y.2⟩ : Algebra.adjoin F ({γ} : Set B)) ⟨star (x : B), hs _ x.2⟩
    ext
    simpa [star_mul] using congrArg Subtype.val h
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  commutes' t := by
    ext
    simp only [Subalgebra.coe_algebraMap]
    exact hk t
end Star
end GlobalTheory.LKCent


