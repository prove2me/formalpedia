-- Prove2me | Definitions.hex_fd.hex_17.Def_ExpAssortNest_BoostFactor
-- name    : ExpAssortNest_BoostFactor
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:11:13.283173+00:00
-- url     : https://prove2.me/theorems/fd17785a-c7e6-5d77-8f0f-a1825b06d6e8
-- title:
--   Definition 3 — boost factors, the multiplier Mult(N,S) and minBF(S)
-- statement:
--   * Boost factor (Definition 3): $\mathrm{BF}(i,S)=\phi(i,S)/\phi(i,[n])$ for $i\in S\cup\{0\}$ (`bf S x`, outside option `none`); without outside option the same ratio for eq. (6) (`bfNo S i`).
--   * Multiplier: $\mathrm{Mult}(N,S)=\big(\sum_{j\in N}v_j/\sum_{j\in N\cap S}v_j\big)^{1-\lambda_N}$.
--   * $\mathrm{minBF}(S)=\arg\min_{k\in S}\mathrm{BF}(k,S)$, the items of $S$ attaining the minimum (Proposition 9), for any boost-factor table.
--   * `AvailIn S x`: $x\in S\cup\{0\}$.
--
--   **Formalization Note** Boost factors are total functions; for an item outside $S$ they are $0$ (the paper only uses $i\in S\cup\{0\}$).
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Definition 3, p. 12; Section 4.4, p. 17; Proposition 9, p. 18

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_bb.hex_4f.Def_ExpAssortNest_NestedLogitNoOutside

namespace ExpAssortNest

/-!
# Boost factors, the multiplier `Mult(N, S)` and `minBF(S)` (Definition 3, Sections 4.1, 4.4)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Definition 3 (p. 12), Section 4.4 (p. 17) and Proposition 9 (p. 18).

* `BF(i, S) := φ(i, S) / φ(i, [n])` for `i ∈ S ∪ {0}` (Definition 3), with the outside option;
  without outside option the same formula with eq. (6) (p. 17).
* `Mult(N, S) := (∑_{j ∈ N} v_j / ∑_{j ∈ N ∩ S} v_j)^{1 − λ_N}` (p. 12).
* `minBF(S) := argmin_{k ∈ S} BF(k, S)`, the items of `S` attaining the minimum (p. 18).
* `S ∪ {0}` membership for an alternative `x : Option (Fin n)`.

**Formalization Note.** `bf S x` is `BF(x, S)` with the outside option `none`; `bfNo S i` is
the boost factor without outside option. Both are total functions: for an item outside `S`
they are `0` (the paper only uses `i ∈ S ∪ {0}`). `minBF bf S` is taken for any boost-factor
table `bf : Finset (Fin n) → Fin n → ℝ`, so that Algorithm 2 can use it on observed values.
-/

/-- `x ∈ S ∪ {0}`: the outside option `none` is always available, an item `some i` iff `i ∈ S`. -/
def AvailIn {n : ℕ} (S : Finset (Fin n)) : Option (Fin n) → Prop
  | none => True
  | some i => i ∈ S

/-- `minBF(S) = argmin_{k ∈ S} BF(k, S)` for a boost-factor table `bf` (Proposition 9, p. 18). -/
noncomputable def minBF {n : ℕ} (bf : Finset (Fin n) → Fin n → ℝ) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  S.filter (fun i => ∀ k ∈ S, bf S i ≤ bf S k)

namespace NestedLogit

variable {n : ℕ} (M : NestedLogit n)

/-- The boost factor `BF(x, S) = φ(x, S) / φ(x, [n])` with outside option (Definition 3). -/
noncomputable def bf (S : Finset (Fin n)) (x : Option (Fin n)) : ℝ :=
  M.phi x S / M.phi x Finset.univ

/-- The boost factor `BF(i, S) = φ(i, S) / φ(i, [n])` without outside option (eq. (6), p. 17). -/
noncomputable def bfNo (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  M.phiNo i S / M.phiNo i Finset.univ

/-- The nest multiplier `Mult(N, S) = (∑_{j ∈ N} v_j / ∑_{j ∈ N ∩ S} v_j)^{1 − λ_N}` (p. 12). -/
noncomputable def mult (N S : Finset (Fin n)) : ℝ :=
  ((∑ j ∈ N, M.v j) / (∑ j ∈ N ∩ S, M.v j)) ^ (1 - M.lam N)

end NestedLogit

end ExpAssortNest


