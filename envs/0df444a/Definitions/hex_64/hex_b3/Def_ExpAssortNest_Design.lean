-- Prove2me | Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design
-- name    : ExpAssortNest_Design
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:00:02.759903+00:00
-- url     : https://prove2.me/theorems/64b33a2a-11bf-5f10-9905-15086d5029b6
-- title:
--   Section 3 — the encoding-based experiment design $S_{\ell,-d}$
-- statement:
--   Items are $[n]$; every item $i$ receives a base-$b$ encoding $\sigma(i)$ with $L=\lceil\log_b n\rceil$ digits $\sigma_\ell(i)\in\{0,\dots,b-1\}$, distinct items receiving distinct encodings. The experiment design is the set of assortments
--   $$S_{\ell,-d}:=\{i\in[n]:\sigma_\ell(i)\neq d\},\qquad \ell=1,\dots,L,\ d=0,\dots,b-1.$$
--   The control assortment $[n]$ is offered in addition and is not a member of the design.
--
--   `IsEncoding σ` records $b\ge 2$, $L=\lceil\log_b n\rceil$ (`Nat.clog b n`) and injectivity of $\sigma$.
--
--   **Formalization Note** Items are `Fin n`, positions `Fin L`, digits `Fin b`. `design σ` is the finite set of the assortments $S_{\ell,-d}$ (coinciding assortments are listed once); assortments may be empty or equal to $[n]$.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Section 3, p. 10

import Mathlib

namespace ExpAssortNest

/-!
# The encoding-based experiment design (Section 3)

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Section 3, p. 10.

Every item `i ∈ [n]` receives a base-`b` encoding `σ(i)` with `L = ⌈log_b n⌉` digits
`σ_ℓ(i) ∈ {0, …, b − 1}`; the only requirement is that distinct items get distinct encodings.
The design `S` consists of the `b·L` assortments
`S_{ℓ,−d} := {i ∈ [n] : σ_ℓ(i) ≠ d}` for `ℓ = 1, …, L` and `d = 0, …, b − 1`.
The control assortment `[n]` is offered in addition and is not a member of `S`.

**Formalization Note.**
* Items are `Fin n` (the paper's item `i` is `i − 1`), digit positions are `Fin L`
  (position `ℓ` is `ℓ − 1`) and digits are `Fin b`.
* An encoding is any map `σ : Fin n → Fin L → Fin b`; `IsEncoding` records the paper's
  requirements `b ≥ 2`, `L = ⌈log_b n⌉` (`Nat.clog b n`) and injectivity.
* `design σ` is the *set* of the assortments `S_{ℓ,−d}` (a `Finset` of assortments, so
  coinciding assortments are listed once). Assortments may be empty or equal to `[n]`.
-/

/-- The experimental assortment `S_{ℓ,−d} = {i ∈ [n] : σ_ℓ(i) ≠ d}` (p. 10). -/
def assort {n L b : ℕ} (σ : Fin n → Fin L → Fin b) (ℓ : Fin L) (d : Fin b) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => σ i ℓ ≠ d)

/-- The experiment design `S = {S_{ℓ,−d} : ℓ = 1, …, L, d = 0, …, b − 1}` (p. 10). -/
def design {n L b : ℕ} (σ : Fin n → Fin L → Fin b) : Finset (Finset (Fin n)) :=
  Finset.univ.image (fun p : Fin L × Fin b => assort σ p.1 p.2)

/-- The requirements of Section 3 on an encoding: base `b ≥ 2`, `L = ⌈log_b n⌉` digits, and
distinct items receive distinct encodings. -/
def IsEncoding {n L b : ℕ} (σ : Fin n → Fin L → Fin b) : Prop :=
  2 ≤ b ∧ L = Nat.clog b n ∧ Function.Injective σ

end ExpAssortNest


