-- Prove2me | Definitions.hex_63.hex_ae.Def_LinTimeQEC_Explicit
-- name    : LinTimeQEC_Explicit
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:22.640344+00:00
-- url     : https://prove2.me/theorems/63ae7d4a-3a0f-5831-aac2-592a374fc4fa
-- title:
--   Explicit code families: descriptions computable in time polynomial in the block length
-- statement:
--   A family $(Q_k)$ with block lengths $N_k$ and descriptions $\mathrm{tok}_k$ (lists of naturals) is **explicit** if one Turing machine, given a block length $N$ in unary, outputs the description of the member with block length $N$ (and the empty list if there is none) within a polynomial in $N$ steps, for all $N\ge N_0$. Built on the published `PolyTimeData` (Mathlib multi-stack Turing machines).
--
--   **Formalization Note** For a family with strictly increasing block lengths this is equivalent to computing $Q_k$ from $k$ in time polynomial in $N_k$ (enumerate members until the block length exceeds $N$).
-- source:
--   arXiv:2603.04543v2, Theorem 2, p. 2; proof of Theorem 2, Section 7, p. 42

import Mathlib
import Definitions.hex_98.hex_3e.Def_FullRankSmallSetQLTC_IndependentChecks_Explicit

set_option autoImplicit false

/-!
Explicitness of a code family: its description is computable in time polynomial in the block
length (Wills, Lin, Zhang, Hsieh, arXiv:2603.04543v2, Theorem 2, p. 2, and its proof in
Section 7, p. 42). Built on the published `FullRankSmallSetQLTC.IndependentChecks.PolyTimeData`
(Mathlib's multi-stack Turing machines, index read in unary).
-/

namespace LinTimeQEC

open FullRankSmallSetQLTC.IndependentChecks

open Classical in
/-- A family indexed by `k` with block lengths `size k` and descriptions `tok k` is explicit:
one Turing machine, given a block length `N` in unary, outputs the description of the member
with block length `N` (and the empty list when there is none) in time polynomial in `N`, for
all `N` from some `N₀` on. -/
def ExplicitInSize (size : ℕ → ℕ) (tok : ℕ → List ℕ) : Prop :=
  ∃ N₀ : ℕ, PolyTimeData (fun N => if h : ∃ k, size k = N then tok (Nat.find h) else []) N₀

end LinTimeQEC


