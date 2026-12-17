-- Prove2me | Definitions.hex_33.hex_12.Def_PrivPrivSPA_Prior
-- name    : PrivPrivSPA_Prior
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:02:48.624045+00:00
-- url     : https://prove2.me/theorems/331276b2-8001-5785-bdeb-70b05e66804a
-- title:
--   Symmetric prior on a countable value space; maximal and minimal welfare; prior conditions
-- statement:
--   1. **Prior** (p. 7): a countable value space $V\subseteq[0,1]$ with greatest element $\bar v=\max V$, and a probability mass function $\lambda$ on $\mathbb R^N$ supported in $V^N$ and symmetric, $\lambda(v\circ\xi)=\lambda(v)$ for every permutation $\xi$ (footnote 6). $\mathrm{supp}(\lambda)$ is the set of profiles of positive mass.
--   2. $\overline{\mathrm{WEL}}=\mathbb E_\lambda[\max_i v_i]$ (p. 9) and $\underline{\mathrm{WEL}}=\mathbb E_\lambda[\min_i v_i]$ (p. 23).
--   3. **Nondegenerate maximum** (p. 9): $\max_i v_i$ is not constant on $\mathrm{supp}(\lambda)$.
--   4. **Proposition 4.2's condition** (p. 22): every $v\in\mathrm{supp}(\lambda)$ is a common value ($v_i=v_j$ for all $i,j$) or has one bidder $i$ with $v_i>0$ and $v_j=0$ for $j\ne i$.
--   5. **IPV** (p. 23): $\lambda$ is the product of its one-dimensional marginals; $\mathrm{BS}^F=\mathbb E_\lambda[\max(v)-\mathrm{secmax}(v)]$.
--
--   **Formalization Note** "Discrete" is read as countable. Symmetry is a standing assumption of the whole paper ("Throughout this work", p. 7), so it is part of the structure.
-- source:
--   Liu, Tang, Wang and Zhang, Private Private Information in Second-Price Auction, arXiv:2604.24530v2, Section 2, p. 7 (footnote 6); p. 9; Proposition 4.2, p. 22; Section 5, p. 23

import Mathlib
import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction

/-!
# Symmetric prior on a discrete value space; WEL̄, WEL̲ and the prior conditions

Liu, Tang, Wang and Zhang, *Private Private Information in Second-Price Auction*,
arXiv:2604.24530v2, Section 2 (p. 7, footnote 6), p. 9, Proposition 4.2 (p. 22), Section 5 (p. 23).

**Formalization Note.**
* The value space `V ⊆ [0,1]` is "discrete" (p. 7), read as *countable* (finite or countably
  infinite); `v̄ = max V` is required to exist (`IsGreatest V vbar`).
* The prior `λ ∈ Δ(V^N)` is a probability mass function `pmf` on `Fin N → ℝ` whose support lies
  in `V^N`; `law` is the corresponding (Borel) probability measure. `supp(λ)` is `pmf.support`.
* Symmetry (exchangeability, footnote 6) is `λ(v ∘ ξ) = λ(v)` for every permutation `ξ`; it is a
  standing assumption of the whole paper ("Throughout this work", p. 7), so it is a field.
* `welMax = E_λ[max_i v_i]` is the paper's `WEL̄` (p. 9) and `welMin = E_λ[min_i v_i]` its `WEL̲`
  (p. 23). Values lie in `[0,1]`, so both integrands are bounded and integrable.
* `MaxNondegenerate`: `max_i v_i` is not constant on `supp(λ)` (Section 3 standing assumption,
  p. 9, footnote 11).
* `CommonOrSinglePositive` is the prior condition of Proposition 4.2 (p. 22).
* `IsIPV`: the prior is a product measure (Section 5, p. 23), i.e. `λ` equals the product of its
  one-dimensional marginals. `bsFull = E_λ[max(v) − secmax(v)]` is `BS^F` (p. 23).
-/

open MeasureTheory

namespace PrivPrivSPA

/-- A symmetric (exchangeable) prior on `V^N` for a countable value space `V ⊆ [0,1]` with a
greatest element `v̄` (Section 2, p. 7). -/
structure SymPrior (N : ℕ) where
  /-- The common value space `V`. -/
  V : Set ℝ
  V_subset : V ⊆ Set.Icc (0 : ℝ) 1
  V_countable : V.Countable
  /-- `v̄ = max V`, the top of the bid space `B = [0, v̄]`. -/
  vbar : ℝ
  vbar_isGreatest : IsGreatest V vbar
  /-- The prior probability mass function `λ`. -/
  pmf : PMF (Fin N → ℝ)
  support_subset : ∀ v ∈ pmf.support, ∀ i, v i ∈ V
  /-- Exchangeability (footnote 6). -/
  symm : ∀ (ξ : Equiv.Perm (Fin N)) (v : Fin N → ℝ), pmf (v ∘ ξ) = pmf v

variable {N : ℕ}

/-- The prior as a probability measure on value profiles. -/
noncomputable def SymPrior.law (P : SymPrior N) : Measure (Fin N → ℝ) := P.pmf.toMeasure

/-- `WEL̄ = E_λ[max_i v_i]` (p. 9). -/
noncomputable def SymPrior.welMax (P : SymPrior N) : ℝ := ∫ v, maxv v ∂P.law

/-- `WEL̲ = E_λ[min_i v_i]` (p. 23). -/
noncomputable def SymPrior.welMin (P : SymPrior N) : ℝ := ∫ v, minv v ∂P.law

/-- Section 3 standing assumption (p. 9): `max_i v_i` is not constant on `supp(λ)`. -/
def SymPrior.MaxNondegenerate (P : SymPrior N) : Prop :=
  ∃ v ∈ P.pmf.support, ∃ w ∈ P.pmf.support, maxv v ≠ maxv w

/-- The prior condition of Proposition 4.2 (p. 22): every profile in `supp(λ)` is a common
value, or has exactly one bidder with a positive value and all others zero. -/
def SymPrior.CommonOrSinglePositive (P : SymPrior N) : Prop :=
  ∀ v ∈ P.pmf.support, (∀ i j, v i = v j) ∨ ∃ i, 0 < v i ∧ ∀ j, j ≠ i → v j = 0

/-- The IPV setting (p. 23): the prior is the product of its one-dimensional marginals. -/
def SymPrior.IsIPV (P : SymPrior N) : Prop :=
  P.law = Measure.pi (fun i => P.law.map (fun v : Fin N → ℝ => v i))

/-- `BS^F = E_λ[max(v) − secmax(v)]` (p. 23): bidders' surplus under full revelation. -/
noncomputable def SymPrior.bsFull (P : SymPrior N) : ℝ := ∫ v, (maxv v - secmax v) ∂P.law

end PrivPrivSPA


