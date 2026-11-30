-- Prove2me | Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
-- name    : ColomboGeneralK2_OddSeparatedPowers
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:16:06.339873+00:00
-- url     : https://prove2.me/theorems/712076f0-5d89-5ada-ac1e-04ab466e6e01
-- title:
--   Odd Separated Powers
-- statement:
--   Definitions and structural lemmas for Odd Separated Powers, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
namespace ColomboGeneralK2.OddSeparatedPowers
noncomputable section
def separatedPowerMatrix (m r : Nat) (y z : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ (z j - y i) ^ r
def shiftedLeft (m r : Nat) (c : ℝ) (y : Fin m → ℝ) :
    Matrix (Fin m) (Fin (r + 1)) ℝ :=
  fun i k ↦ (r.choose (k : Nat) : ℝ) * (c - y i) ^ (k : Nat)
def shiftedRight (m r : Nat) (c : ℝ) (z : Fin m → ℝ) :
    Matrix (Fin (r + 1)) (Fin m) ℝ :=
  fun k j ↦ (z j - c) ^ (r - (k : Nat))
def generalizedVandermonde (m : Nat) (x : Fin m → ℝ) (e : Fin m → Nat) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ x i ^ e j
def injectionRange {m n : Nat} (p : Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.image p
noncomputable def injectionRangeEquiv {m n : Nat} (p : Fin m → Fin n)
    (hp : Function.Injective p) : Fin m ≃ injectionRange p :=
  Equiv.ofBijective (fun i ↦ ⟨p i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) <| by
    constructor
    · intro i j hij
      exact hp (Subtype.ext_iff.mp hij)
    · intro u
      obtain ⟨i, hi, hpi⟩ := Finset.mem_image.mp u.2
      exact ⟨i, Subtype.ext hpi⟩
noncomputable def sortedInjection {m n : Nat} (p : Fin m → Fin n)
    (hp : Function.Injective p) : Fin m ↪o Fin n :=
  Finset.orderEmbOfFin (injectionRange p) <| by
    rw [injectionRange, Finset.card_image_of_injective _ hp, Finset.card_univ,
      Fintype.card_fin]
noncomputable def sortingPermutation {m n : Nat} (p : Fin m → Fin n)
    (hp : Function.Injective p) : Equiv.Perm (Fin m) :=
  (injectionRangeEquiv p hp).trans
    (Finset.orderIsoOfFin (injectionRange p) (by
      rw [injectionRange, Finset.card_image_of_injective _ hp, Finset.card_univ,
        Fintype.card_fin])).symm.toEquiv
@[simp]
theorem sortedInjection_sortingPermutation {m n : Nat} (p : Fin m → Fin n)
    (hp : Function.Injective p) (i : Fin m) :
    sortedInjection p hp (sortingPermutation p hp i) = p i := by
  let hs : (injectionRange p).card = m := by
    rw [injectionRange, Finset.card_image_of_injective _ hp, Finset.card_univ,
      Fintype.card_fin]
  change ((Finset.orderIsoOfFin (injectionRange p) hs)
      ((Finset.orderIsoOfFin (injectionRange p) hs).symm
        (injectionRangeEquiv p hp i)) : Fin n) = p i
  simp [injectionRangeEquiv]
  rfl
set_option maxHeartbeats 800000 in
/-- Every injection of finite ordinals is uniquely an increasing injection
followed by a permutation. -/
noncomputable def injectionEquivSortedPerm (m n : Nat) :
    {p : Fin m → Fin n // Function.Injective p} ≃
      (Fin m ↪o Fin n) × Equiv.Perm (Fin m) :=
  (Equiv.ofBijective
    (fun p : (Fin m ↪o Fin n) × Equiv.Perm (Fin m) ↦
      ⟨fun i ↦ p.1 (p.2 i), p.1.injective.comp p.2.injective⟩) <| by
      constructor
      · rintro ⟨e, τ⟩ ⟨e', τ'⟩ h
        have hrange : Set.range e = Set.range e' := by
          ext u
          constructor
          · rintro ⟨i, rfl⟩
            refine ⟨τ' (τ.symm i), ?_⟩
            have hi := congr_fun (congr_arg Subtype.val h) (τ.symm i)
            simpa using hi.symm
          · rintro ⟨i, rfl⟩
            refine ⟨τ (τ'.symm i), ?_⟩
            have hi := congr_fun (congr_arg Subtype.val h) (τ'.symm i)
            simpa using hi
        have hfun : (e : Fin m → Fin n) = e' :=
          (e.strictMono.range_inj e'.strictMono).mp hrange
        have he : e = e' := DFunLike.ext e e' (congr_fun hfun)
        subst e'
        apply Prod.ext
        · rfl
        · apply Equiv.ext
          intro i
          apply e.injective
          exact congr_fun (congr_arg Subtype.val h) i
      · intro p
        refine ⟨⟨sortedInjection (p : Fin m → Fin n) p.2,
          sortingPermutation (p : Fin m → Fin n) p.2⟩, ?_⟩
        apply Subtype.ext
        funext i
        exact sortedInjection_sortingPermutation
          (p := (p : Fin m → Fin n)) (hp := p.property) i).symm
end
end ColomboGeneralK2.OddSeparatedPowers


