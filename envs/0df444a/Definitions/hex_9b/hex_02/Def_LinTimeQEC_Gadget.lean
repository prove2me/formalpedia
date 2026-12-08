-- Prove2me | Definitions.hex_9b.hex_02.Def_LinTimeQEC_Gadget
-- name    : LinTimeQEC_Gadget
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:11.595256+00:00
-- url     : https://prove2.me/theorems/9b025b29-a259-5a26-9a7d-e9031fb5ca0a
-- title:
--   Z-gadget graphs and the Erdős-Rényi mixture E_{D1,D2,p1,p2}
-- statement:
--   A **Z-gadget** with parameters $(D_1,D_2,d_1,d_1',d_2)$ is a simple graph on $Y_1=Z_1=[D_1]$, $Y_2=Z_2=[D_2]$ with edges only in $Y_1\times Z_2$, $Z_1\times Y_2$, $Y_2\times Z_2$ (no $Y_1$-$Z_1$ edges), where $(Y_1,Z_2)$ and $(Z_1,Y_2)$ are $(d_1,d_1')$-biregular ($Y_1$, $Z_1$ vertices of degree $d_1$) and $(Y_2,Z_2)$ is $(d_2,d_2)$-biregular (Lemma 6.3). For an edge set, $N_{Z_2}(A_1\cup A_2)$ ($A_1\subseteq Y_1$, $A_2\subseteq Y_2$) and $N_{Y_2}(B_1\cup B_2)$ ($B_1\subseteq Z_1$, $B_2\subseteq Z_2$) are the neighbourhoods.
--
--   $E_{D_1,D_2,p_1,p_2}$ (p. 40): each pair in $Y_1\times Z_2$ and $Z_1\times Y_2$ is an edge independently with probability $p_1$, each pair in $Y_2\times Z_2$ with probability $p_2$; $\Pr[S]$ is the sum of the product weights $\prod p^{[\text{edge}]}(1-p)^{[\text{non-edge}]}$ over outcomes in $S$.
--
--   $\varepsilon_{t_1,t_2}=t_1p_1+t_2p_2+\sqrt{4(t_1+t_2)\log D/((t_1p_1+t_2p_2)D_2)}$ with natural log (Lemma 6.5).
-- source:
--   arXiv:2603.04543v2, Lemma 6.3, p. 36; Section 6.2.4, pp. 39-40

import Mathlib

set_option autoImplicit false

/-!
Z-gadget graphs and the Erdős–Rényi mixture `E_{D1,D2,p1,p2}` (Wills, Lin, Zhang, Hsieh,
arXiv:2603.04543v2, Lemma 6.3, p. 36; Section 6.2.4, pp. 39–40).
-/

namespace LinTimeQEC

open Classical in
/-- A Z-gadget graph shape (Lemma 6.3): vertex sets `Y1 = Z1 = [D1]`, `Y2 = Z2 = [D2]`, edges
`yz` between `Y1` and `Z2`, `zy` between `Z1` and `Y2`, `w` between `Y2` and `Z2`, no edges
between `Y1` and `Z1` (a simple graph); `(Y1, Z2)` and `(Z1, Y2)` are `(d1, d1′)`-biregular
(`Y1`, `Z1` vertices have degree `d1`) and `(Y2, Z2)` is `(d2, d2)`-biregular. -/
structure ZGadget (D1 D2 d1 d1' d2 : ℕ) where
  /-- Edges `Y1 — Z2`. -/
  yz : Fin D1 → Fin D2 → Bool
  /-- Edges `Z1 — Y2`. -/
  zy : Fin D1 → Fin D2 → Bool
  /-- Edges `Y2 — Z2`. -/
  w : Fin D2 → Fin D2 → Bool
  deg_yz_l : ∀ y, (Finset.univ.filter fun z => yz y z = true).card = d1
  deg_yz_r : ∀ z, (Finset.univ.filter fun y => yz y z = true).card = d1'
  deg_zy_l : ∀ z, (Finset.univ.filter fun y => zy z y = true).card = d1
  deg_zy_r : ∀ y, (Finset.univ.filter fun z => zy z y = true).card = d1'
  deg_w_l : ∀ y, (Finset.univ.filter fun z => w y z = true).card = d2
  deg_w_r : ∀ z, (Finset.univ.filter fun y => w y z = true).card = d2

/-- The edge sets of a graph on `Y1 ∪ Y2 ∪ Z1 ∪ Z2` with edges only in `Y1 × Z2`,
`Z1 × Y2`, `Y2 × Z2`: `(yz, zy, w)` as in `ZGadget`. -/
abbrev GadgetEdges (D1 D2 : ℕ) :=
  (Fin D1 → Fin D2 → Bool) × (Fin D1 → Fin D2 → Bool) × (Fin D2 → Fin D2 → Bool)

/-- `N_{Z2}(A1 ∪ A2)` for `A1 ⊆ Y1`, `A2 ⊆ Y2`. -/
def nbrZ2 {D1 D2 : ℕ} (E : GadgetEdges D1 D2) (A1 : Finset (Fin D1)) (A2 : Finset (Fin D2)) :
    Finset (Fin D2) :=
  Finset.univ.filter fun z => (∃ y ∈ A1, E.1 y z = true) ∨ (∃ y ∈ A2, E.2.2 y z = true)

/-- `N_{Y2}(B1 ∪ B2)` for `B1 ⊆ Z1`, `B2 ⊆ Z2`. -/
def nbrY2 {D1 D2 : ℕ} (E : GadgetEdges D1 D2) (B1 : Finset (Fin D1)) (B2 : Finset (Fin D2)) :
    Finset (Fin D2) :=
  Finset.univ.filter fun y => (∃ z ∈ B1, E.2.1 z y = true) ∨ (∃ z ∈ B2, E.2.2 y z = true)

/-- The edge sets of a Z-gadget. -/
def ZGadget.edges {D1 D2 d1 d1' d2 : ℕ} (H : ZGadget D1 D2 d1 d1' d2) : GadgetEdges D1 D2 :=
  (H.yz, H.zy, H.w)

/-- Probability weight of one edge indicator: `p` if present, `1 − p` if absent. -/
def edgeWeight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- The probability of an outcome `E` under `E_{D1,D2,p1,p2}` (p. 40): every pair in
`Y1 × Z2` and in `Z1 × Y2` is an edge independently with probability `p1`, every pair in
`Y2 × Z2` with probability `p2`. -/
def erWeight {D1 D2 : ℕ} (p1 p2 : ℝ) (E : GadgetEdges D1 D2) : ℝ :=
  (∏ y, ∏ z, edgeWeight p1 (E.1 y z)) * (∏ z, ∏ y, edgeWeight p1 (E.2.1 z y)) *
    (∏ y, ∏ z, edgeWeight p2 (E.2.2 y z))

open Classical in
/-- The probability `Pr_{E ∼ E_{D1,D2,p1,p2}}[S(E)]` of an event `S`. -/
noncomputable def erProb (D1 D2 : ℕ) (p1 p2 : ℝ) (S : GadgetEdges D1 D2 → Prop) : ℝ :=
  ∑ E : GadgetEdges D1 D2, if S E then erWeight p1 p2 E else 0

/-- `ε_{t1,t2} = t1 p1 + t2 p2 + √(4(t1+t2) log D / ((t1 p1 + t2 p2) D2))` of Lemma 6.5
(natural logarithm). -/
noncomputable def lemma65Eps (D D2 : ℕ) (p1 p2 : ℝ) (t1 t2 : ℕ) : ℝ :=
  t1 * p1 + t2 * p2 + Real.sqrt (4 * (t1 + t2) * Real.log D / ((t1 * p1 + t2 * p2) * D2))

end LinTimeQEC


