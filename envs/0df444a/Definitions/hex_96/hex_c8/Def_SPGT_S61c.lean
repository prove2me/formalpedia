-- Prove2me | Definitions.hex_96.hex_c8.Def_SPGT_S61c
-- name    : SPGT_S61c
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:49.739833+00:00
-- url     : https://prove2.me/theorems/96c829d4-025d-54f6-9253-624611ef4a5b
-- title:
--   Outcomes 4-5 of CRST 6.1
-- statement:
--   The fourth or fifth outcome of CRST 6.1. Let $L(H)$ be an appearance of a 3-connected graph $J$ in a graph $G$ (rungs $R_{uv}$) and let $Y\subseteq V(G)$. Then `Out45` asserts that either
--
--   1. $J=K_4$ and $|V(H)|=6$ (equivalently $|E(H)|=|V(L(H))|=8$), or
--   2. $J=K_4$, $L(H)$ is degenerate, and there exist nonadjacent $y,y'\in Y$ such that, writing $a$-$b$-$c$-$d$ for the edges of the 4-cycle of $H$ through the four branch-vertices and $p,q,r,s$ for the third edges with $\{a,b,p\},\{b,c,q\},\{c,d,r\},\{d,a,s\}$ sharing an end, the neighbours of $y$ in $L(H)$ are $a,b,d,q,r$ and possibly $c$, and the neighbours of $y'$ in $L(H)$ are $b,c,d,p,s$ and possibly $a$.
--
--   These are the last two outcomes of 6.1; claim (1) of its proof produces exactly them.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), p. 86, statement 6.1 (fourth and fifth outcomes)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

namespace SPGT.S61

open StrongPerfectGraph.Main SPGT

/-- The fourth or fifth outcome of CRST 6.1 (for the anticonnected set `Y`): `J = K₄` and
`|V(H)| = 6`, or the special degenerate `K₄` configuration with two nonadjacent `y, y' ∈ Y`. -/
def Out45 {W V : Type*} (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Y : Set V) : Prop :=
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

end SPGT.S61


