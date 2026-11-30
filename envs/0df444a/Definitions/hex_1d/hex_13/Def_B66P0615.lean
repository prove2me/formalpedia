-- Prove2me | Definitions.hex_1d.hex_13.Def_B66P0615
-- name    : B66P0615
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:23:53.446562+00:00
-- url     : https://prove2.me/theorems/1d137ff7-0fc0-523d-afe7-1e6f465dd3e6
-- title:
--   Finite coefficient spaces, mixed Hasse measurements and deterministic linear query trees
-- statement:
--   Hasse measurements are coefficients after a Boolean translation. The support bound is given as part of the input, not inferred from black-box values.
-- source:
--   Formalized research result, inventory entry P06-15.

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace BooleanHasse
open Polynomial
def lower {ι : Type} (A : Finset (ι → ℕ)) := ∀ γ∈A, ∀ δ : ι → ℕ, (∀ i,δ i≤γ i) → δ∈A
noncomputable def atom (K : Type) [Field K] (a d : ℕ) : K := (((X : K[X])+C ((a%2:ℕ):K))^d).coeff (a/2)
noncomputable def measure {ι K : Type} [Fintype ι] [Field K] (A : Finset (ι → ℕ)) (a : A) : (A → K) →ₗ[K] K where
  toFun c := ∑ d : A,c d*(∏ i, atom K (a.1 i) (d.1 i))
  map_add' f g := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' t f := by simp [Finset.mul_sum,mul_assoc]
inductive Query (K V : Type) [Field K] [AddCommGroup V] [Module K V] : ℕ → Type where
  | done {q} (answer : Bool) : Query K V q
  | ask {q} (test : V →ₗ[K] K) (next : K → Query K V q) : Query K V (q+1)
def Query.run {K V : Type} [Field K] [AddCommGroup V] [Module K V] {q : ℕ} : Query K V q → V → Bool
  | .done b,_ => b
  | .ask f k,v => (k (f v)).run v
end BooleanHasse


