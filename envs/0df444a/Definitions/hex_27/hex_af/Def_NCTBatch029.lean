-- Prove2me | Definitions.hex_27.hex_af.Def_NCTBatch029
-- name    : NCTBatch029
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:04:48.818029+00:00
-- url     : https://prove2.me/theorems/27afa277-0ea1-55fb-9fcd-b777dedc5f66
-- title:
--   Self-dual bases and degrees of finite fields
-- statement:
--   Factoring the extension degree into prime powers supplies the arithmetic for a tower of fields. Self-dual and normal bases give coordinate identities used to reduce the field size in polynomial tests.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/SelfDual.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.BinaryDegreeFactors.

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.LowDegree.BinaryDegreeFactors -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-!
# Prime-power degree decomposition

This list is used only in the proof of the all-degrees constructor. The
executable constructor computes the same prime-power factors by bounded unary
arithmetic. Indices outside the prime support contribute the neutral factor one.
-/

namespace MIPRE.LowDegree.BinaryDegreeFactors

/-- Prime-power degree factors in ascending base order, including neutral factors. -/
def degreeFactors (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (n + 1) => (i : ℕ) ^ n.factorization (i : ℕ))

/-- The complete bounded list reconstructs every positive input degree. -/
theorem degreeFactors_prod (n : ℕ) (hn : 0 < n) : (degreeFactors n).prod = n := by
  rw [degreeFactors, List.prod_ofFn,
    Fin.prod_univ_eq_prod_range (fun i => i ^ n.factorization i)]
  have hs : n.primeFactors ⊆ Finset.range (n + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; omega)
  have he : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ Finset.range (n + 1), p ^ n.factorization p := by
    apply Finset.prod_subset hs
    intro p _ hp
    have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]
  rw [← he, ← Nat.prod_primeFactors_pow_factorization hn.ne']

/-- Distinct prime indices contribute coprime powers; all other indices contribute one. -/
theorem degreeFactors_pairwise (n : ℕ) : (degreeFactors n).Pairwise Nat.Coprime := by
  rw [degreeFactors, List.pairwise_ofFn]
  intro i j hij
  by_cases hi : (i : ℕ).Prime
  · by_cases hj : (j : ℕ).Prime
    · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hi hj).mpr
        (by exact ne_of_lt (show (i : ℕ) < (j : ℕ) from hij)))
    · simp [Nat.factorization_eq_zero_of_not_prime n hj]
  · simp [Nat.factorization_eq_zero_of_not_prime n hi]

/-- Every listed factor divides the requested degree. -/
theorem degreeFactors_dvd (n : ℕ) (hn : 0 < n) {d : ℕ} (hd : d ∈ degreeFactors n) : d ∣ n := by
  rw [← degreeFactors_prod n hn]
  exact List.dvd_prod hd

/-- Every listed factor is positive, including neutral factors. -/
theorem degreeFactors_pos (n : ℕ) (hn : 0 < n) {d : ℕ} (hd : d ∈ degreeFactors n) : 0 < d := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := degreeFactors_dvd n hn hd
  rw [hz, zero_dvd_iff] at h
  omega

/-- The degree cap applies to every listed prime power. -/
theorem degreeFactors_le (n : ℕ) (hn : 0 < n) {d : ℕ} (hd : d ∈ degreeFactors n) : d ≤ n :=
  Nat.le_of_dvd hn (degreeFactors_dvd n hn hd)

/-- Each prefix product remains a divisor of the requested degree. -/
theorem prefix_prod_dvd (n : ℕ) (hn : 0 < n) (pre post : List ℕ)
    (h : degreeFactors n = pre ++ post) : pre.prod ∣ n := by
  rw [← degreeFactors_prod n hn, h, List.prod_append]
  exact dvd_mul_right _ _

end MIPRE.LowDegree.BinaryDegreeFactors

end

/- MIPRE.Foundations.LowDegree.SelfDual -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Self-dual and normal bases, and the downsize identities

The vocabulary of blueprint `lem:self-dual-basis` and of the paper's `\downsize` maps
(`preliminaries.tex`, `sec:ff-representations`): a basis of `K / F` is *self-dual* when its
trace-form Gram matrix is the identity, and *normal* when its vectors are the Frobenius orbit
of a single element.

The two identities proved here are items 1 and 2 of the paper's `lem:downsize_field`, and they
are the reason the pipeline insists on self-duality:

* `coord_eq_trace` — the coordinates of `x` are its trace pairings, `κ(x)ᵢ = tr(x eᵢ)`, so
  `\downsize` is computed by the trace form and needs no matrix inversion;
* `trace_mul_eq_dot` — `tr(xy) = κ(x) · κ(y)`, so the trace form becomes the standard inner
  product on coordinates.

Both need only self-duality, not normality and not odd degree (ledger node `1.1.6.1.11`).
Normality is what the introspection and Pauli-basis interfaces need on top, and is the harder
half of `lem:self-dual-basis`.
-/

namespace MIPRE.LowDegree

open Finset

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {ι : Type*}

/-- `b` is a **self-dual** basis for the trace form of `K / F`: `tr(eᵢ eⱼ) = δᵢⱼ`, that is,
the Gram matrix of `Algebra.traceForm` in `b` is the identity. -/
def IsSelfDualBasis [DecidableEq ι] (b : Module.Basis ι F K) : Prop :=
  ∀ i j, Algebra.trace F K (b i * b j) = if i = j then 1 else 0

/-- `b` is a **normal** basis of `K / F`: its vectors are the Frobenius orbit
`α, α^q, α^{q²}, …` of a single `α`, where `q = #F`. -/
def IsNormalBasis [Fintype F] {k : ℕ} (b : Module.Basis (Fin k) F K) : Prop :=
  ∃ α : K, ∀ i : Fin k, b i = α ^ (Fintype.card F ^ (i : ℕ))

variable [Fintype ι] [DecidableEq ι]

/-- **The coordinates of a self-dual basis are trace pairings** (`lem:downsize_field`, item 1):
`κ(x)ᵢ = tr(x eᵢ)`. -/
theorem coord_eq_trace {b : Module.Basis ι F K} (hb : IsSelfDualBasis b) (x : K) (i : ι) :
    b.repr x i = Algebra.trace F K (x * b i) := by
  conv_rhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  have key : ∀ j : ι, Algebra.trace F K ((b.repr x j • b j) * b i)
      = if j = i then b.repr x j else 0 := by
    intro j
    rw [smul_mul_assoc, map_smul, hb j i, smul_eq_mul]
    split <;> simp
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp

/-- **The trace form is the coordinate inner product** (`lem:downsize_field`, item 2):
`tr(xy) = κ(x) · κ(y)`. -/
theorem trace_mul_eq_dot {b : Module.Basis ι F K} (hb : IsSelfDualBasis b) (x y : K) :
    Algebra.trace F K (x * y) = ∑ i, b.repr x i * b.repr y i := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm (b i) y, ← coord_eq_trace hb y i]

end MIPRE.LowDegree

end


