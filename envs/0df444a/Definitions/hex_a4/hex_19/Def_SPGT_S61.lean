-- Prove2me | Definitions.hex_a4.hex_19.Def_SPGT_S61
-- name    : SPGT_S61
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T12:06:02.901273+00:00
-- url     : https://prove2.me/theorems/a419d20b-e978-5a3e-8135-201e00239738
-- title:
--   Vocabulary for CRST 6.1 (minimal Y)
-- statement:
--   Vocabulary for the proof of CRST 6.1 (major attachments to a line graph) after $Y$ has been reduced to a minimal anticonnected set.
--
--   Let $L(H)$ be an appearance of a 3-connected graph $J$ in a Berge graph $G$, encoded by rungs $R_{uv}$ (the path $L(B_{uv})$ for the branch $B_{uv}$ of the bipartite subdivision $H$ of $J$), and let $Q$ be an antipath (an induced path of $\overline G$) with ends $y_1$ (first) and $y_2$ (last); put $Y = V(Q)$.
--
--   1. $X$ (`Ycomp`) is the set of $Y$-complete vertices; $X_1$ (`Xone`) is the set of $(Y\setminus\{y_1\})$-complete vertices that are not $Y$-complete, and $X_2$ (`Xtwo`) likewise with $y_2$.
--   2. `Setting`: $G$ Berge, $J$ 3-connected, $L(H)$ an appearance, $|Y|\ge 2$, every vertex of $Y$ major, the $Y$-complete vertices do not saturate $L(H)$, while the $(Y\setminus\{y_i\})$-complete vertices do ($i=1,2$).
--   3. `Outcome`: the five outcomes of the corrected 6.1 (an overshadowed appearance; $J=K_{3,3}$, degenerate, and a $J$-enlargement appears in $G$ or $\overline G$; $J\in\{K_{3,3},K_4\}$, degenerate, and $K_4$ has a nondegenerate appearance in $\overline G$; $J=K_4$ and $|V(H)|=6$; the special degenerate $K_4$ configuration).
--   4. `Config1`: the hypothesis of claim (1): $J=K_4$, the branch-vertices of $H$ form a 4-cycle $C$ and $X$ consists of at most three edges of $C$.
--   5. `ConfigK33`: the configuration of claim (7): $J=H=K_{3,3}$ with $X, X_1, X_2$ three disjoint perfect matchings ($\varepsilon_{ij}\in X$ for $j=i$, $X_1$ for $j=i+1$, $X_2$ for $j=i+2$, indices mod 3).
--   6. `Holds`: `Config1`, or $J=K_4$ with $|E(H)|=8$, or `ConfigK33`.
--   7. `IsTriad`: a branch-vertex incident with at most one edge of $H$ in $X$.
--   8. `Start`: a branch-vertex $b$ with three distinct neighbours $v_1,v_2,v_3$ in $J$ such that the edge of $H$ at $b$ on the branch to $v_1$ is in $X_1$ and the one on the branch to $v_2$ is in $X_2$.
--
--   **Formalization Note.** Edges of $H$ are vertices of $L(H)$; an edge is incident with the branch-vertex $u$ iff it lies in `appN J R u`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), §6, pp. 85-92, proof of 6.1

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

namespace SPGT.S61

open StrongPerfectGraph.Main SPGT

/-- `X`: the `Y`-complete vertices, where `Y = V(Q)`. -/
def Ycomp {V : Type*} (G : SimpleGraph V) (Q : List V) : Set V :=
  {x | IsCompleteTo G x {y | y ∈ Q}}

/-- `X₁`: the `(Y \ {y₁})`-complete vertices that are not `Y`-complete (`y₁` the first vertex of `Q`). -/
def Xone {V : Type*} (G : SimpleGraph V) (Q : List V) : Set V :=
  {x | IsCompleteTo G x {y | y ∈ Q.tail} ∧ ¬ IsCompleteTo G x {y | y ∈ Q}}

/-- `X₂`: the `(Y \ {y₂})`-complete vertices that are not `Y`-complete (`y₂` the last vertex of `Q`). -/
def Xtwo {V : Type*} (G : SimpleGraph V) (Q : List V) : Set V :=
  {x | IsCompleteTo G x {y | y ∈ Q.dropLast} ∧ ¬ IsCompleteTo G x {y | y ∈ Q}}

/-- The setting of the proof of CRST 6.1 after reducing to a minimal `Y`: `L(H)` (rungs `R`) is an
appearance of the 3-connected graph `J` in the Berge graph `G`, `Y = V(Q)` for an antipath `Q`
(an induced path of `Ḡ`) with at least two vertices, every vertex of `Y` is major, the
`Y`-complete vertices do not saturate `L(H)`, but the `(Y \ {yᵢ})`-complete vertices do. -/
def Setting {W V : Type*} [Fintype W] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) : Prop :=
  IsBerge G ∧ IsThreeConn J ∧ IsAppearance J G R ∧ IsInducedPath Gᶜ Q ∧ 2 ≤ Q.length ∧
    (∀ y ∈ Q, IsMajor J G (appS R) (appN J R) y) ∧
    ¬ Saturates J (appS R) (appN J R) (Ycomp G Q) ∧
    Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}} ∧
    Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}}

/-- The five outcomes of (corrected) CRST 6.1, for the anticonnected set `Y`. -/
def Outcome {W V : Type*} [Fintype W] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Y : Set V) : Prop :=
  ((IsK33Graph J ∨ IsK4Graph J) ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧ (EnlargementAppears J G ∨ EnlargementAppears J Gᶜ)) ∨
    ((IsK33Graph J ∨ IsK4Graph J) ∧ IsDegenerateApp J R ∧ AppearsK4Nondegenerate Gᶜ) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ IsDegenerateApp J R ∧
      ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed p q r s : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (R w₂ w₄).head? = some p ∧ (R w₃ w₁).head? = some q ∧
        (R w₄ w₂).head? = some r ∧ (R w₁ w₃).head? = some s ∧
        ∃ y ∈ Y, ∃ y' ∈ Y, y ≠ y' ∧ ¬ G.Adj y y' ∧
          G.Adj y ea ∧ G.Adj y eb ∧ G.Adj y ed ∧ G.Adj y q ∧ G.Adj y r ∧
          (∀ x ∈ appVerts J R, G.Adj y x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = q ∨ x = r) ∧
          G.Adj y' eb ∧ G.Adj y' ec ∧ G.Adj y' ed ∧ G.Adj y' p ∧ G.Adj y' s ∧
          (∀ x ∈ appVerts J R, G.Adj y' x →
            x = ea ∨ x = eb ∨ x = ec ∨ x = ed ∨ x = p ∨ x = s))

/-- The configuration of claim (1) of CRST 6.1: `J = K₄`, the four branch-vertices of `H` form a
4-cycle `C` (four branches of length one, edges `a, b, c, d` in order) and `X` consists of at most
three edges of `C`. -/
def Config1 {W V : Type*} (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V)
    (Q : List V) : Prop :=
  IsK4Graph J ∧ ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
    ∃ a b c d : V, R w₁ w₂ = [a] ∧ R w₂ w₃ = [b] ∧ R w₃ w₄ = [c] ∧ R w₄ w₁ = [d] ∧
      (∀ x ∈ appVerts J R, x ∈ Ycomp G Q → x = a ∨ x = b ∨ x = c ∨ x = d) ∧
      ¬ (a ∈ Ycomp G Q ∧ b ∈ Ycomp G Q ∧ c ∈ Ycomp G Q ∧ d ∈ Ycomp G Q)

/-- The configuration reached in claim (7) of CRST 6.1: `J = K_{3,3}` (vertices `φ`), every branch
has length one, and the edge `ε i j` of `H = K_{3,3}` lies in `X` if `j = i`, in `X₁` if
`j = i + 1` and in `X₂` if `j = i + 2` (indices mod 3): `X, X₁, X₂` are three disjoint perfect
matchings. -/
def ConfigK33 {W V : Type*} (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V)
    (Q : List V) : Prop :=
  ∃ φ : Fin 3 ⊕ Fin 3 → W, Function.Bijective φ ∧ (∀ i j, J.Adj (φ i) (φ j) ↔ K33.Adj i j) ∧
    ∃ ε : Fin 3 → Fin 3 → V, (∀ i j, R (φ (Sum.inl i)) (φ (Sum.inr j)) = [ε i j]) ∧
      ∀ i : Fin 3, ε i i ∈ Ycomp G Q ∧ ε i (i + 1) ∈ Xone G Q ∧ ε i (i + 2) ∈ Xtwo G Q

/-- The theorem holds via claim (1), the fourth outcome, or claim (7). -/
def Holds {W V : Type*} [Fintype W] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Q : List V) : Prop :=
  Config1 G J R Q ∨ (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨ ConfigK33 G J R Q

/-- A triad: a branch-vertex incident with at most one edge of `H` in `X`. -/
def IsTriad {W V : Type*} (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V)
    (Q : List V) (u : W) : Prop :=
  ∀ e ∈ appN J R u, ∀ e' ∈ appN J R u, e ∈ Ycomp G Q → e' ∈ Ycomp G Q → e = e'

/-- The starting configuration of claims (4)–(7): a branch-vertex `b` with three distinct
neighbours `v₁, v₂, v₃` in `J`, the edge `e₁` of `H` at `b` on the branch to `v₁` in `X₁` and the
edge `e₂` at `b` on the branch to `v₂` in `X₂`. -/
def Start {W V : Type*} (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V)
    (Q : List V) (b v₁ v₂ v₃ : W) : Prop :=
  J.Adj b v₁ ∧ J.Adj b v₂ ∧ J.Adj b v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
    (∃ e, (R b v₁).head? = some e ∧ e ∈ Xone G Q) ∧ (∃ e, (R b v₂).head? = some e ∧ e ∈ Xtwo G Q)

end SPGT.S61


