-- Prove2me | Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:01:45.123991+00:00
-- url     : https://prove2.me/theorems/70996615-9a2b-4cc5-86af-a4018ce1a0a1
-- title:
--   Teichmuller Character Order Generates
-- statement:
--   Definitions and structural lemmas for Teichmuller Character Order Generates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
namespace GlobalTheory.CompanionTheory.Ar.GR.FundGen
def mIdeal {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C]
    (hv : v.Integers R) : Ideal R where
  carrier := {r | v (algebraMap R C r) < 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact v.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hv.map_le_one c)) hx
theorem mem_mIdeal {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C] (hv : v.Integers R) (r : R) :
    r ∈ mIdeal v R hv ↔ v (algebraMap R C r) < 1 := by
  exact Iff.rfl
def toHom {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C]
    (hv : v.Integers R) {p : ℕ} (hp : v (p : C) < 1) (F : Type) [Field F]
    (σ : MulChar F R) (hσ : ∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) :
    F →+* R ⧸ mIdeal v R hv where
  toFun a := Ideal.Quotient.mk _ (σ a)
  map_one' := by rw [map_one, map_one]
  map_mul' a b := by rw [map_mul, map_mul]
  map_zero' := by rw [MulChar.map_zero, map_zero]
  map_add' a b := by
    have hle : Ideal.span {(p : R)} ≤ mIdeal v R hv := by
      rw [Ideal.span_singleton_le_iff_mem, mem_mIdeal]
      simpa using hp
    have := Ideal.Quotient.eq_zero_iff_mem.2 (hle (hσ a b))
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at this
    exact this
end GlobalTheory.CompanionTheory.Ar.GR.FundGen


