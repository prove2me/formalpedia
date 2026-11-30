-- Prove2me | Definitions.hex_83.hex_74.Def_SPGT_S58d
-- name    : SPGT_S58d
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T10:57:22.078754+00:00
-- url     : https://prove2.me/theorems/8374fa22-f0db-5c50-aad8-e79933c77de4
-- title:
--   Outcome of CRST 5.8 and biparity of subdivision vertices
-- statement:
--   Two auxiliary notions for CRST 5.7–5.8, stated for an appearance $L(H)$ of a 3-connected graph $J$ in a graph $G$, encoded by its rungs $R_{uv}$ (the path of $L(H)$ formed by the edges of the branch of $H$ between $u$ and $v$).
--
--   1. **The outcome of 5.8** for a path $P$ of $G$ with ends $p_1, p_2$: either (1) there are vertices $c_1, c_2$ of $H$, not in a common branch, such that $p_i$ is complete to $\delta_H(c_i)$ and there are no other edges between $V(P)$ and $V(L(H))$; or (2) there is an edge $b_1b_2$ of $J$, with $r_i$ the end of $R_{b_1b_2}$ in $N_{b_i}$, such that one of the statements 2(a)–2(d) of CRST 5.8 holds (2(a): $p_1$ complete to $N_{b_1}\setminus\{r_1\}$, $p_2$ has a neighbour in $R_{b_1b_2}\setminus r_1$, and all other edges to $V(L(H))\setminus\{r_1\}$ go from $p_1$ to $N_{b_1}$ or from $p_2$ to $R_{b_1b_2}$; 2(b): $p_i$ complete to $N_{b_i}\setminus\{r_i\}$, no other edges except possibly $p_1r_1, p_2r_2$, and $P$ has the parity of $R_{b_1b_2}$; 2(c): $p_1 = p_2$ is complete to $(N_{b_1}\cup N_{b_2})\setminus\{r_1,r_2\}$, has all its $L(H)$-neighbours in $N_{b_1}\cup N_{b_2}\cup V(R_{b_1b_2})$, and $R_{b_1b_2}$ is even; 2(d): $r_1 = r_2$, $p_i$ complete to $N_{b_i}\setminus\{r_i\}$, no other edges to $V(L(H))\setminus\{r_1\}$, and $P$ is even).
--
--   2. **Biparity of the vertices of $H$.** Given a 2-colouring $\mathrm{col}$ of $V(J)$ with $\mathrm{col}(u)+\mathrm{col}(v) \equiv |E(B_{uv})| \pmod 2$ for every edge $uv$ of $J$ (which exists since $H$ is bipartite), the internal vertex of the branch $B_{uv}$ at distance $k+1$ from $u$ gets colour $\mathrm{col}(u)+k+1$; branch vertices keep their colour.
--
--   **Formalization Note.** `Outcome58 J G R P` is exactly the conclusion of `SPGT.S58.crst_5_8` after the choice of the path; vertices of $H$ are `IsHVertex` terms (`inl w` for a branch vertex, `inr (u, v, k)` for the vertex between the $k$-th and $(k+1)$-st edges of $B_{uv}$), and `hcol col` is the induced colouring.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 77-82, 5.7 and 5.8

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

namespace SPGT.S58

/-- The outcome of CRST 5.8 for a path `P` (listed `p₁ … p₂`) of `G` with respect to the
appearance `R` of `J`: statement 1 or one of 2(a)–2(d). -/
def Outcome58 {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (P : List V) : Prop :=
    ∃ p₁ p₂ : V,
      P.head? = some p₁ ∧ P.getLast? = some p₂ ∧
      ((∃ c₁ c₂, IsHVertex J R c₁ ∧ IsHVertex J R c₂ ∧
          ¬ (∃ a b, J.Adj a b ∧ HOnBranch c₁ a b ∧ HOnBranch c₂ a b) ∧
          (∀ x ∈ HDelta J R c₁, G.Adj p₁ x) ∧ (∀ x ∈ HDelta J R c₂, G.Adj p₂ x) ∧
          ∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
            (z = p₁ ∧ x ∈ HDelta J R c₁) ∨ (z = p₂ ∧ x ∈ HDelta J R c₂)) ∨
       (∃ b₁ b₂ r₁ r₂, J.Adj b₁ b₂ ∧ (R b₁ b₂).head? = some r₁ ∧ (R b₁ b₂).getLast? = some r₂ ∧
          (((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∃ x ∈ R b₁ b₂, x ≠ r₁ ∧ G.Adj p₂ x) ∧
              ∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ R b₁ b₂)) ∨
           ((∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              P.length % 2 = (R b₁ b₂).length % 2) ∨
           (p₁ = p₂ ∧ (∀ x, x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ → x ≠ r₁ → x ≠ r₂ → G.Adj p₁ x) ∧
              (∀ x ∈ appVerts J R, G.Adj p₁ x →
                x ∈ appN J R b₁ ∨ x ∈ appN J R b₂ ∨ x ∈ R b₁ b₂) ∧
              Even ((R b₁ b₂).length - 1)) ∨
           (r₁ = r₂ ∧ (∀ x ∈ appN J R b₁, x ≠ r₁ → G.Adj p₁ x) ∧
              (∀ x ∈ appN J R b₂, x ≠ r₂ → G.Adj p₂ x) ∧
              (∀ z ∈ P, ∀ x ∈ appVerts J R, x ≠ r₁ → G.Adj z x →
                (z = p₁ ∧ x ∈ appN J R b₁) ∨ (z = p₂ ∧ x ∈ appN J R b₂)) ∧
              Even (P.length - 1)))))

/-- The biparity of a vertex of the subdivision `H` underlying an appearance, relative to a
2-colouring `col` of the branch vertices with `col u + col v = |B_{uv}|`: the internal vertex
`inr (u, v, k)` is at distance `k + 1` from `u` along the branch. -/
def hcol {W : Type*} (col : W → ZMod 2) : W ⊕ (W × W × ℕ) → ZMod 2
  | Sum.inl w => col w
  | Sum.inr (u, _, k) => col u + ((k + 1 : ℕ) : ZMod 2)

end SPGT.S58


