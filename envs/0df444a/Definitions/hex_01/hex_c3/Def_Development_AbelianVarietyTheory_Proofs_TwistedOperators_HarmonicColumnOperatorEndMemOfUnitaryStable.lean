-- Prove2me | Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarmonicColumnOperatorEndMemOfUnitaryStable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T19:44:03.580051+00:00
-- url     : https://prove2.me/theorems/01c32653-864a-436b-9618-6c619746e650
-- title:
--   Harmonic Column Operator End Mem Of Unitary Stable
-- statement:
--   Definitions and structural lemmas for Harmonic Column Operator End Mem Of Unitary Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HarmonicColumnOperatorEndMemOfUnitaryStable.lean

import Mathlib
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
open MvPolynomial Matrix
namespace GlobalTheory.Harm
section ColDerM
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
noncomputable def colDerM (t : T) (X : Matrix κ κ R) : Derivation R (Poly R T p q κ) (Poly R T p q κ) :=
  mkDerivation R fun v => match v with
    | (t', Sum.inl a, j) => if t' = t then xForm t a (X j) else 0
    | (t', Sum.inr b, j) => if t' = t then -yForm t b (fun r => X r j) else 0
end ColDerM
end GlobalTheory.Harm
namespace GlobalTheory.Harm
section ColDerLin
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ]
end ColDerLin
section Rot
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
def blockMat (k l : κ) (c s s' : ℂ) : Matrix κ κ ℂ :=
  1 + single k k (c - 1) + single l l (c - 1) + single l k s + single k l s'
end Rot
end GlobalTheory.Harm
namespace GlobalTheory.Harm
section Vandermonde
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
end Vandermonde
section Torus
variable {R : Type*} [CommRing R] {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ]
noncomputable def diagInvAt (k : κ) (u : Rˣ) : GL κ R :=
  ⟨diagonal (Function.update 1 k ↑u⁻¹), diagonal (Function.update 1 k ↑u),
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
      by_cases h : i = k <;> simp [h],
    by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
      by_cases h : i = k <;> simp [h]⟩
end Torus
section Unitary
variable {T : Type*} [DecidableEq T] {κ : Type*} [Fintype κ] [DecidableEq κ]
def unitaryGL (M : Matrix κ κ ℂ) (h : M * star M = 1) : GL κ ℂ :=
  ⟨M, star M, h, (mul_eq_one_comm_of_card_eq κ κ ℂ rfl).mp h⟩
end Unitary
section Main
variable {T : Type*} [DecidableEq T] {p q : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
end Main
end GlobalTheory.Harm
namespace GlobalTheory.Harm
end GlobalTheory.Harm


