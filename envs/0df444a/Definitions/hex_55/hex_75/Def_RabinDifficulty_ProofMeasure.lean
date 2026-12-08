-- Prove2me | Definitions.hex_55.hex_75.Def_RabinDifficulty_ProofMeasure
-- name    : RabinDifficulty_ProofMeasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:48.196679+00:00
-- url     : https://prove2.me/theorems/55756fb8-2523-5d84-a158-70f086d44d9d
-- title:
--   Measures on proofs $m(L,P)$ and the counting function $\nu(L,n)$ (Definition 1)
-- statement:
--   **Definition 1.** A function $m(L,P)$, defined for pairs where $L$ is a Post system and $P$ is a proof of $L$, with integral values, is a **measure on proofs** if (a) $m$ is primitive recursive; (b) for every system $L$ and number $n$ there are only finitely many, $\nu(L,n)$, proofs $P$ of $L$ with $m(L,P)\le n$; (c) $\nu(L,n)$ is primitive recursive.
--
--   **Formalization Note** Values are in $\mathbb N$. `m` is a total function `PostSystem → List Word → ℕ`; (a) and (c) are `Primrec₂` for the `Primcodable` encodings of systems and proofs. Being a proof is primitive recursive, so a measure defined on proofs extends by $0$ to a primitive recursive total function, and only values on proofs are ever used. `nu m L n` is `Set.ncard` of $\{P \mid P \text{ proof of } L,\ m(L,P)\le n\}$, its number of elements by (b). `ProofMeasure` bundles a function with the three conditions.
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Definition 1, pp. 4-5 (PDF 7-8)

import Mathlib
import Definitions.hex_da.hex_9e.Def_RabinDifficulty_PostSystem

/-!
# Measures on proofs (Definition 1)

Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Definition 1, pp. 4-5 (PDF 7-8):

"A function m(L,P) defined for pairs L,P, where L is a Post system and P is a proof of L, and
assuming integral values, will be called a measure on proofs if the following conditions are
satisfied. (a) m is primitive recursive. (b) Given a system L and a number n there is only a
finite number ν(L,n) of proofs P of L such that m(L,P) ≤ n. (c) The function ν(L,n) is
primitive recursive."

Conventions.
* Values are natural numbers ("integer" means 0, 1, 2, … throughout the report).
* `m` is a total function `PostSystem → List Word → ℕ`; only its values on pairs where `P` is
  a proof of `L` enter (b), (c) and every later definition. Being a proof is a primitive
  recursive property of the codes, so a measure defined on proofs only extends by `0` to a
  primitive recursive total function, and the restriction of a total one is a measure on proofs.
* "primitive recursive" for functions of `(L, P)` and `(L, n)` is Mathlib's `Primrec₂` for the
  `Primcodable` encoding of `PostSystem` and of `List Word` (Mathlib's list encoding).
* `ν(L,n)` is the cardinality of `{P | P proof of L, m(L,P) ≤ n}` (`Set.ncard`, which is the
  number of elements because (b) makes the set finite).
-/

namespace RabinDifficulty

open PostSystem

/-- The set of proofs `P` of `L` with `m(L,P) ≤ n`. -/
def proofsBelow (m : PostSystem → List Word → ℕ) (L : PostSystem) (n : ℕ) : Set (List Word) :=
  {P | L.IsProof P ∧ m L P ≤ n}

/-- `ν(L,n)`: the number of proofs `P` of `L` with `m(L,P) ≤ n`. -/
noncomputable def nu (m : PostSystem → List Word → ℕ) (L : PostSystem) (n : ℕ) : ℕ :=
  (proofsBelow m L n).ncard

/-- Definition 1: `m` is a measure on proofs. -/
structure IsProofMeasure (m : PostSystem → List Word → ℕ) : Prop where
  /-- (a) `m` is primitive recursive. -/
  primrec : Primrec₂ m
  /-- (b) for every system `L` and number `n` only finitely many proofs `P` of `L` have
  `m(L,P) ≤ n`. -/
  finite : ∀ (L : PostSystem) (n : ℕ), (proofsBelow m L n).Finite
  /-- (c) `ν(L,n)` is primitive recursive. -/
  nu_primrec : Primrec₂ (nu m)

/-- A measure on proofs (Definition 1), bundled. -/
structure ProofMeasure where
  toFun : PostSystem → List Word → ℕ
  isMeasure : IsProofMeasure toFun

instance : CoeFun ProofMeasure (fun _ => PostSystem → List Word → ℕ) := ⟨ProofMeasure.toFun⟩

end RabinDifficulty


