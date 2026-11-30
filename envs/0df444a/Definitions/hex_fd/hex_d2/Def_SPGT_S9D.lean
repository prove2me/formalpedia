-- Prove2me | Definitions.hex_fd.hex_d2.Def_SPGT_S9D
-- name    : SPGT_S9D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T12:37:32.646999+00:00
-- url     : https://prove2.me/theorems/fdd242df-617d-5cac-a6d6-777b07569c42
-- title:
--   Rungs of the $K_4$ appearance induced by a knot
-- statement:
--   Let $(P_1,P_2,Q_1,Q_2)$ be a knot in a graph $G$ whose antipaths have one edge, $Q_1=x_1\text{-}y_1$ and $Q_2=x_2\text{-}y_2$; write $a_i,b_i$ for the first and last vertex of $P_i$. As observed in CRST (p. 108), the graph induced by the knot is then a degenerate appearance $L(H)$ of $K_4$: with the vertices of $K_4$ numbered $0,1,2,3$, the branches of $H$ correspond to the rungs
--
--   $$
--   R_{01}=P_1,\quad R_{23}=P_2,\quad R_{02}=x_1,\quad R_{13}=y_1,\quad R_{03}=x_2,\quad R_{12}=y_2 ,
--   $$
--
--   and $R_{vu}$ is $R_{uv}$ read backwards. The four one-vertex rungs form the $4$-cycle $0\text{-}2\text{-}1\text{-}3$, and $\delta_H(0)=\{a_1,x_1,x_2\}$, $\delta_H(1)=\{b_1,y_1,y_2\}$, $\delta_H(2)=\{x_1,y_2,a_2\}$, $\delta_H(3)=\{x_2,y_1,b_2\}$.
--
--   This definition lets the results on appearances (5.8, 6.1) be applied to knots.
--
--   **Formalization Note** `knotR P₁ P₂ Q₁ Q₂ i j` is the rung list for the ordered pair $(i,j)$; for $Q_j=[x_j,y_j]$ the one-vertex rungs are `Q.take 1 = [x]` and `Q.drop 1 = [y]`. The rung system format is that of the definition `SPGT_LineGraph` (`IsAppearance`).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, p. 108 (a degenerate appearance of K4 viewed as a knot) and 9.2, p. 109

import Mathlib

namespace SPGT.S9D

/-- The rungs of the degenerate appearance of `K₄` given by a knot `(P₁, P₂, Q₁, Q₂)` whose
antipaths have one edge (CRST p. 108): `R 0 1 = P₁`, `R 2 3 = P₂`, `R 0 2 = [x₁]`, `R 1 3 = [y₁]`,
`R 0 3 = [x₂]`, `R 1 2 = [y₂]` (and the reversed lists for the reversed pairs). -/
def knotR {V : Type*} (P₁ P₂ Q₁ Q₂ : List V) (i j : Fin 4) : List V :=
  if i.val = 0 ∧ j.val = 1 then P₁ else
  if i.val = 1 ∧ j.val = 0 then P₁.reverse else
  if i.val = 2 ∧ j.val = 3 then P₂ else
  if i.val = 3 ∧ j.val = 2 then P₂.reverse else
  if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then Q₁.take 1 else
  if (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) then Q₁.drop 1 else
  if (i.val = 0 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 0) then Q₂.take 1 else
  if (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) then Q₂.drop 1 else []

end SPGT.S9D


