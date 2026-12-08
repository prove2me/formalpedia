-- Prove2me | Definitions.hex_f7.hex_71.Def_PurifMetrology_Protocol
-- name    : PurifMetrology_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:56.303767+00:00
-- url     : https://prove2.me/theorems/f771056c-2f9b-5fee-ad83-ada96eb52d30
-- title:
--   Theorem 2 and End Matter — random purification followed by two stages of individual measurements
-- statement:
--   A two-stage protocol (TwoStageProtocol m d r) specifies, for every number of copies n: a number n₁(n) ≤ n of Stage-1 copies; for each Stage-1 copy k < n₁(n) a POVM M1 n k with finitely many outcomes on one copy of ℂ^d ⊗ ℂ^r; for each Stage-1 outcome string s and each of the remaining n − n₁(n) copies a POVM M2 n s k with finitely many outcomes; and an estimator θ̂(n)(s, ℓ) ∈ ℝ^m.
--
--   Run on ρ^{⊗n} with a random purification channel R = Φ^{d,r}_n (a channel with the published specification IsRPC d r n, Eq. (20)), the joint outcome (s, ℓ) has law Tr[R(ρ^{⊗n}) (F_1 ⊗ ⋯ ⊗ F_n)], where F_t is the Stage-1 element M1 n t (s_t) on the first n₁(n) copies and the Stage-2 element M2 n s k (ℓ_k) on the others. mean and mse are the mean of θ̂(n) and its MSEM (Eq. (1)) at θ under this law.
--
--   **Formalization Note** The class contains the paper's protocol (End Matter: Stage 1 individual 3-design measurements, Stage 2 individual measurements chosen from the Stage-1 rough estimate, estimator the average of per-copy estimates). Registers are ordered (A₁B₁)⋯(AₙBₙ) as in MixedCloning.Optimal.
-- source:
--   arXiv:2605.03975v3, Theorem 2 and Eq. (20), p. 4; End Matter, pp. 7–8

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_2d.hex_ba.Def_PurifMetrology_msem

/-!
# The measurement protocols of Theorem 2

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3, Theorem 2
and Eq. (20), p. 4 (PDF 4); End Matter, pp. 7–8 (PDF 7–8).

A protocol acts on `n` copies of `ρ_θ`.  First a random purification channel
`Φ^{d,r}_n : L((ℂ^d)^{⊗n}) → L((ℂ^d ⊗ ℂ^r)^{⊗n})` is applied to `ρ_θ^{⊗n}`.  It is any channel with
the published specification `MixedCloning.Optimal.IsRPC d r n` (Eq. (20):
`Φ^{d,r}_n(ρ^{⊗n}) = E_U[((1 ⊗ U) ψ (1 ⊗ U†))^{⊗n}]`, `U` Haar on `U(r)`, `ψ` any purification of
`ρ` on `ℂ^d ⊗ ℂ^r`).  Then every copy is measured individually:

* Stage 1: on the first `n₁(n)` copies, single-copy POVMs `M1 n k` (copy `k`), outcomes `s`;
* Stage 2: on the remaining `n₂ = n − n₁(n)` copies, single-copy POVMs `M2 n s k` that may depend on
  the Stage-1 outcomes `s`, outcomes `ℓ`;

and the estimate is `θ̂(n)(s, ℓ) ∈ ℝ^m`.  Outcome alphabets are finite (`Fin (K1 n)`, `Fin (K2 n)`).
This is the two-stage class of the End Matter (Stage 1 tomography, Stage 2 locally optimal
individual measurements chosen from the Stage-1 outcome).  The registers of the `n` copies are
ordered `(A₁B₁) ⋯ (AₙBₙ)` as in `MixedCloning.Optimal`; the measurement on outcome `(s, ℓ)` is the
product operator `⊗_t F_t`.
-/

namespace PurifMetrology

open Matrix MixedCloning.Optimal
open scoped ComplexOrder

/-- A two-stage protocol for `m` parameters of a `d`-dimensional state of rank `r`, for every
number of copies `n`. -/
structure TwoStageProtocol (m d r : ℕ) where
  /-- the number `n₁(n)` of Stage-1 copies -/
  n1 : ℕ → ℕ
  n1_le : ∀ n, n1 n ≤ n
  /-- the number of outcomes of each Stage-1 measurement -/
  K1 : ℕ → ℕ
  /-- the number of outcomes of each Stage-2 measurement -/
  K2 : ℕ → ℕ
  /-- Stage-1 POVM on copy `k < n₁(n)` -/
  M1 : (n : ℕ) → Fin (n1 n) → Fin (K1 n) → Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ
  /-- Stage-2 POVM on copy `k < n − n₁(n)`, chosen from the Stage-1 outcomes `s` -/
  M2 : (n : ℕ) → (Fin (n1 n) → Fin (K1 n)) → Fin (n - n1 n) → Fin (K2 n) →
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ
  /-- the estimator `θ̂(n)(s, ℓ)` -/
  est : (n : ℕ) → (Fin (n1 n) → Fin (K1 n)) × (Fin (n - n1 n) → Fin (K2 n)) →
    EuclideanSpace ℝ (Fin m)
  povm1 : ∀ n k, IsPOVM (M1 n k)
  povm2 : ∀ n s k, IsPOVM (M2 n s k)

/-- The product operator `F₀ ⊗ ⋯ ⊗ F_{n−1}` on `n` registers. -/
def tensorProd {a : Type} {n : ℕ} (F : Fin n → Matrix a a ℂ) : Op (Word a n) :=
  fun i j => ∏ t, F t (i t) (j t)

namespace TwoStageProtocol

variable {m d r : ℕ} (P : TwoStageProtocol m d r)

/-- The joint outcome `(s, ℓ)` for `n` copies. -/
abbrev Outcome (n : ℕ) : Type :=
  (Fin (P.n1 n) → Fin (P.K1 n)) × (Fin (n - P.n1 n) → Fin (P.K2 n))

/-- The POVM element applied to copy `t` for the joint outcome `o = (s, ℓ)`. -/
def copyOp (n : ℕ) (o : P.Outcome n) (t : Fin n) : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  if h : (t : ℕ) < P.n1 n then P.M1 n ⟨t, h⟩ (o.1 ⟨t, h⟩)
  else P.M2 n o.1 ⟨t - P.n1 n, by have := t.isLt; omega⟩
    (o.2 ⟨t - P.n1 n, by have := t.isLt; omega⟩)

/-- The law of the joint outcome `(s, ℓ)` when the protocol (with the channel `R`) is run on
`σ^{⊗n}`: `Tr[R(σ^{⊗n}) (⊗_t F_t)]`. -/
noncomputable def law (n : ℕ)
    (R : QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n))
    (σ : Matrix (Fin d) (Fin d) ℂ) (o : P.Outcome n) : ℝ :=
  (R (tensorPower n σ) * tensorProd (P.copyOp n o)).trace.re

/-- `E[θ̂(n)]` on `σ^{⊗n}`. -/
noncomputable def mean (n : ℕ)
    (R : QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n))
    (σ : Matrix (Fin d) (Fin d) ℂ) : EuclideanSpace ℝ (Fin m) :=
  estMean (P.law n R σ) (P.est n)

/-- The MSEM `V(θ̂(n))` at `θ` (Eq. (1)) on `σ^{⊗n}`. -/
noncomputable def mse (n : ℕ)
    (R : QAlgorithms.Superop (Word (Fin d) n) (Word (Fin d × Fin r) n))
    (σ : Matrix (Fin d) (Fin d) ℂ) (θ : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  msem (P.law n R σ) (P.est n) θ

end TwoStageProtocol

end PurifMetrology


