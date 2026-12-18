-- Prove2me | Definitions.hex_a2.hex_d5.Def_AxiomaticProportionality_NaturalWitnesses
-- name    : AxiomaticProportionality_NaturalWitnesses
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:39.277098+00:00
-- url     : https://prove2.me/theorems/a2d53d89-7e7e-585f-ae36-6b5f7fcbfd0e
-- title:
--   Natural witness functions of EJR+, PJR+, PJR, EJR, JR and the core
-- statement:
--   The **natural witness** of a committee $W$ in $\mathcal I$ is the set of groups that the notion's definition forbids (printed p. 14 for EJR+):
--   - $w_{\mathrm{EJR+}}(\mathcal I,W)$: the $\ell$-large $N'\subseteq N_c$ ($\ell\in[k]$, $c\in C\setminus W$) with $|A_i\cap W|<\ell$ for all $i\in N'$;
--   - $w_{\mathrm{PJR+}}$: the same groups with $|\bigcup_{i\in N'}(A_i\cap W)|<\ell$;
--   - $w_{\mathrm{PJR}}$, $w_{\mathrm{EJR}}$: the $\ell$-large, $\ell$-cohesive groups that fail the PJR or EJR bound;
--   - $w_{\mathrm{JR}}$: the groups with $|N'|\ge n/k$, $\bigcap A_i\neq\emptyset$ and $A_i\cap W=\emptyset$ for all members;
--   - $w_{\mathrm{Core}}$: the non-empty $N'$ for which some $T\subseteq C$ with $|N'|\ge|T|n/k$ has $|A_i\cap T|>|A_i\cap W|$ for all members.
-- source:
--   Dong, Peters, An Axiomatic Analysis of Proportionality Notions in Approval-Based Multiwinner Voting, arXiv:2605.04612v1, §4, natural witness of EJR+, printed p. 14 (PDF p. 15); JR printed p. 35, PJR/EJR printed pp. 36–37, core printed p. 38

import Mathlib
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions
import Definitions.hex_e6.hex_ed.Def_AxiomaticProportionality_Witness

/-!
# Natural witness functions of PJR, EJR, PJR+, EJR+, JR and the core (Dong–Peters)

arXiv:2605.04612v1, printed p. 14 (PDF p. 15): for a notion defined by "no group violates
condition X", the natural witness of `W` in `I` is the set of violating groups. `w_EJR+` is printed
there; the others follow the same pattern (JR's is printed in the proof of Proposition 30, printed
p. 35, PDF p. 36; PJR's and EJR's in Propositions 31–32, the core's in Proposition 33).
-/

namespace AxiomaticProportionality

/-- **`w_EJR+`** (printed p. 14, PDF p. 15): `N'` is a natural witness for an EJR+ violation of `W`
in `I` if there exist `ℓ ∈ [k]` and `c ∈ C ∖ W` with `N' ⊆ N_c`, `|N'| ≥ ℓ n / k` and
`|A_i ∩ W| < ℓ` for all `i ∈ N'`. -/
def wEJRPlus : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ c ∈ I.C \ W, N' ⊆ I.supporters c ∧ I.IsLarge ℓ N' ∧
    ∀ i ∈ N', (I.A i ∩ W).card < ℓ}

/-- **`w_PJR+`**: the groups `N' ⊆ N_c` (`c ∈ C ∖ W`) that are `ℓ`-large for some `ℓ ∈ [k]` with
`|⋃_{i ∈ N'} (A_i ∩ W)| < ℓ`. -/
def wPJRPlus : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ ∃ c ∈ I.C \ W, N' ⊆ I.supporters c ∧ I.IsLarge ℓ N' ∧
    (I.groupWinners W N').card < ℓ}

/-- **`w_PJR`** (Proposition 31's proof): the `ℓ`-large and `ℓ`-cohesive groups `N'` (`ℓ ∈ [k]`)
with `|W ∩ ⋃_{i ∈ N'} A_i| < ℓ`. -/
def wPJR : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ I.IsLarge ℓ N' ∧ I.IsCohesive ℓ N' ∧
    (I.groupWinners W N').card < ℓ}

/-- **`w_EJR`** (Proposition 32's proof): the `ℓ`-large and `ℓ`-cohesive groups `N'` (`ℓ ∈ [k]`)
with `|A_i ∩ W| < ℓ` for all `i ∈ N'`. -/
def wEJR : WitnessFn := fun I W =>
  {N' | ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ I.k ∧ I.IsLarge ℓ N' ∧ I.IsCohesive ℓ N' ∧
    ∀ i ∈ N', (I.A i ∩ W).card < ℓ}

/-- **`w_JR`** (Proposition 30's proof, printed p. 35, PDF p. 36): the groups `N'` with
`|N'| ≥ n / k`, `⋂_{i ∈ N'} A_i ≠ ∅` and `A_i ∩ W = ∅` for all `i ∈ N'`. -/
def wJR : WitnessFn := fun I W =>
  {N' | I.IsLarge 1 N' ∧ I.IsCohesive 1 N' ∧ ∀ i ∈ N', I.A i ∩ W = ∅}

/-- **`w_Core`** (Proposition 33's proof): the non-empty groups `N'` for which some `T ⊆ C` has
`|N'| ≥ |T| n / k` and `|A_i ∩ T| > |A_i ∩ W|` for all `i ∈ N'`. -/
def wCore : WitnessFn := fun I W =>
  {N' | N'.Nonempty ∧ ∃ T : Finset ℕ, T ⊆ I.C ∧ T.card * I.n ≤ I.k * N'.card ∧
    ∀ i ∈ N', (I.A i ∩ W).card < (I.A i ∩ T).card}

end AxiomaticProportionality


