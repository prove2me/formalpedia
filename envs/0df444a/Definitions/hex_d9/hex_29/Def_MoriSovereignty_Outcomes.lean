-- Prove2me | Definitions.hex_d9.hex_29.Def_MoriSovereignty_Outcomes
-- name    : MoriSovereignty_Outcomes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:04.31661+00:00
-- url     : https://prove2.me/theorems/d92989d7-50c7-560b-bfb7-3263b87bada2
-- title:
--   Social outcomes $X=\prod_i X_i$, $X_{-i}$, $X_{-J}$, and outcome assembly
-- statement:
--   There is a finite set $I$ of individuals; individual $i$ has a set $X_i$ of individual outcomes, and a social outcome is $x = (x_1,\dots,x_n) \in X = X_1 \times \dots \times X_n$. For $i \in I$, $X_{-i} = \prod_{j \ne i} X_j$, and for $J \subseteq I$, $X_{-J} = \prod_{\ell \in I \setminus J} X_\ell$, with the projections $x \mapsto x_{-i}$ and $x \mapsto x_{-J}$. The outcome $(x_i, x_{-i})$ is assembled from $x_i \in X_i$ and $x_{-i} \in X_{-i}$, and $(a_j, b_k, z_{-jk})$ is the outcome $z$ with $j$'s outcome replaced by $a$ and $k$'s by $b$.
--
--   **Formalization Note** Individuals are a type `ι`, outcomes dependent functions `∀ j, X j`; $X_{-i}$ is indexed by the subtype `{j // j ≠ i}` and $X_{-J}$ by `{j // j ∉ J}`.
-- source:
--   Mori, Individual Sovereignty and Other-Regarding Preferences, arXiv:2606.25904v2, §2, p. 5; §3, p. 10; Appendix A.2, pp. 24–25

import Mathlib

namespace MoriSovereignty

/-- **Outcomes of the others** `X_{-i} = ∏_{j ≠ i} X_j` (Mori, *Individual Sovereignty and
Other-Regarding Preferences*, arXiv:2606.25904v2, §2, p. 5).

**Formalization Note** The individuals form a type `ι`; individual `j`'s outcome set is `X j`, and a
social outcome is a dependent function `x : ∀ j, X j` (the product `X = X_1 × ⋯ × X_n`). `X_{-i}` is
the product over the subtype `{j // j ≠ i}`. -/
abbrev Others {ι : Type*} (X : ι → Type*) (i : ι) : Type _ := ∀ j : {j : ι // j ≠ i}, X j.1

/-- The projection `x ↦ x_{-i}` of a social outcome onto `X_{-i}` (arXiv:2606.25904v2, §2, p. 5). -/
def projOthers {ι : Type*} {X : ι → Type*} (i : ι) (x : ∀ j, X j) : Others X i :=
  fun j => x j.1

/-- **Outcomes outside a group** `X_{-J} = ∏_{ℓ ∈ I \ J} X_ℓ` (arXiv:2606.25904v2, §3, p. 10). -/
abbrev Outside {ι : Type*} (X : ι → Type*) (J : Set ι) : Type _ := ∀ j : {j : ι // j ∉ J}, X j.1

/-- The projection `x ↦ x_{-J}` onto `X_{-J}` (arXiv:2606.25904v2, §3, p. 10). -/
def projOutside {ι : Type*} {X : ι → Type*} (J : Set ι) (x : ∀ j, X j) : Outside X J :=
  fun j => x j.1

/-- The social outcome `(x_i, x_{-i})` assembled from `x_i ∈ X_i` and `x_{-i} ∈ X_{-i}`
(arXiv:2606.25904v2, §2, p. 5, and Definition 8, p. 20). -/
def joinAt {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (xi : X i) (xo : Others X i) :
    ∀ j, X j :=
  fun j => if h : j = i then h ▸ xi else xo ⟨j, h⟩

/-- The social outcome `(a_j, b_k, z_{-jk})`: the outcome `z` with individual `j`'s outcome replaced
by `a` and individual `k`'s by `b` (arXiv:2606.25904v2, Appendix A.2, pp. 24–25, written there
`(x_j, x_k, x_{-jk})`).

**Formalization Note** `x_{-jk}` is carried by the coordinates of `z` other than `j` and `k`; the
coordinates `z j`, `z k` are overwritten. -/
def update2 {ι : Type*} [DecidableEq ι] {X : ι → Type*} (z : ∀ j, X j) (j : ι) (a : X j) (k : ι)
    (b : X k) : ∀ i, X i :=
  Function.update (Function.update z j a) k b

end MoriSovereignty


