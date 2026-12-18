-- Prove2me | Definitions.hex_e8.hex_e9.Def_IdentifyControl_StrongUGC
-- name    : IdentifyControl_StrongUGC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T10:20:32.928174+00:00
-- url     : https://prove2.me/theorems/e8e9613b-78b9-5eee-abd5-54331d3b54e4
-- title:
--   The Strong Unique Games Conjecture and the $p$-biased measure
-- statement:
--   Two notions from Sections 3 and 4 of Khot and Regev.
--
--   **Strong Unique Games Conjecture** (Khot–Regev, Conjecture 3.1). A Unique Games instance $\Phi$ has variables $X=\{0,\dots,n-1\}$, alphabet $[N]$, and a list of constraints $(u,v,\pi)$ with $\pi$ a permutation of $[N]$. A labeling $\ell : X\to[N]$ satisfies $(u,v,\pi)$ when $\pi(\ell(u))=\ell(v)$. A $t$-labeling $L$ gives every variable a set $L(x)\subseteq[N]$ of at most $t$ labels, and satisfies $(u,v,\pi)$ when $\pi(a)\in L(v)$ for some $a\in L(u)$. The conjecture states: for all $\eta,r>0$ and every $t\in\mathbb N$ there is an alphabet size $N$ such that every $\mathrm{NP}$ language $L$ over a finite nonempty alphabet maps, by a polynomial-time map $x\mapsto\Phi_x$, to instances with alphabet $[N]$, at least one variable, and no constraint between a variable and itself, such that
--
--   1. (YES case) if $x\in L$, there are a labeling $\ell$ and a set $X'\subseteq X$ with $|X'|\ge(1-\eta)|X|$ such that $\ell$ satisfies all constraints between variables of $X'$;
--   2. (NO case) if $x\notin L$, then for every $t$-labeling $L$ and every set $X'\subseteq X$ with $|X'|\ge r|X|$, some constraint between variables of $X'$ is not satisfied by $L$.
--
--   **The $p$-biased measure.** For a family $\mathcal F$ of subsets of $[N]$ and $p\in\mathbb R$,
--
--   $$
--   \mu_p(\mathcal F)=\sum_{F\in\mathcal F}p^{|F|}(1-p)^{N-|F|}.
--   $$
--
--   The Strong UGC is the starting point of the reduction of Section 4, and $\mu_p$ gives the weights of its long-code blocks.
--
--   **Formalization Note** The instance code used for polynomial-time computability is `UGInst.enc` followed by the number of variables in unary (`encS`). Constraints between a variable and itself are excluded, and instances have at least one variable; both restrictions can be met from Conjecture 3.1 by standard padding and copying.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 3, Conjecture 3.1 (p. 8), and Section 4.1 (p. 12, the p-biased measure mu_p)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

/-!
# The Strong Unique Games Conjecture of Khot and Regev

Khot and Regev (J. Comput. Syst. Sci. 74 (2008), Conjecture 3.1) use a variant of the Unique Games
Conjecture in which the completeness and soundness conditions speak about sets of variables
inside which *all* constraints are satisfied, and soundness also excludes `t`-labelings (each
variable receives up to `t` labels; a constraint is satisfied when some pair of labels matches).
It is implied by the Unique Games Conjecture (their Theorem 3.2).
-/

namespace IdentifyControl.KR

/-- The code of a Unique Games instance for the strong conjecture: the code `UGInst.enc`, followed
by the number of variables in unary (`1` repeated, then the separator `2`). -/
def encS (G : UGInst) : List (Fin 3) := G.enc ++ List.replicate G.n 1 ++ [2]

/-- **Strong Unique Games Conjecture** (Khot–Regev, Conjecture 3.1), for non-bipartite unweighted
Unique Games instances without constraints between a variable and itself: for every `η, r > 0`
and every `t`, there is an alphabet size `N` such that every `NP` language over a finite nonempty
alphabet reduces in polynomial time to instances with alphabet `[N]` and at least one variable,
mapping
* members to instances with a labeling `ℓ` and a set `X'` of at least `(1 - η)|X|` variables such
  that `ℓ` satisfies all constraints between variables of `X'`;
* non-members to instances in which, for every `t`-labeling `Lt` and every set `X'` of at least
  `r|X|` variables, some constraint between variables of `X'` is not satisfied by `Lt`. -/
def StrongUGC : Prop :=
  ∀ η r : ℝ, 0 < η → 0 < r → ∀ t : ℕ, ∃ N : ℕ,
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'] (L : CookPvsNP.Lang Sym'),
      L ∈ CookPvsNP.NP Sym' →
        ∃ red : List Sym' → UGInst,
          CookPvsNP.PolyTimeComputable (fun x => encS (red x)) ∧
          ∀ x, (red x).N = N ∧ 0 < (red x).n ∧ (∀ e ∈ (red x).edges, e.1 ≠ e.2.1) ∧
            (x ∈ L → ∃ (ℓ : Fin (red x).n → Fin (red x).N) (X' : Finset (Fin (red x).n)),
              (1 - η) * (red x).n ≤ X'.card ∧
              ∀ e ∈ (red x).edges, e.1 ∈ X' → e.2.1 ∈ X' → e.2.2 (ℓ e.1) = ℓ e.2.1) ∧
            (x ∉ L → ∀ Lt : Fin (red x).n → Finset (Fin (red x).N), (∀ y, (Lt y).card ≤ t) →
              ∀ X' : Finset (Fin (red x).n), r * (red x).n ≤ X'.card →
                ∃ e ∈ (red x).edges, e.1 ∈ X' ∧ e.2.1 ∈ X' ∧ ∀ a ∈ Lt e.1, e.2.2 a ∉ Lt e.2.1)

/-- The `p`-biased measure of a family of subsets of `[N]`. -/
noncomputable def muP {N : ℕ} (p : ℝ) (𝓕 : Finset (Finset (Fin N))) : ℝ :=
  ∑ F ∈ 𝓕, p ^ F.card * (1 - p) ^ (N - F.card)

end IdentifyControl.KR


