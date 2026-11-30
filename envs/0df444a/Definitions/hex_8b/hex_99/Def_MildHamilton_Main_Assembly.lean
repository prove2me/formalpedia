-- Prove2me | Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
-- name    : MildHamilton_Main_Assembly
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:00:12.255957+00:00
-- url     : https://prove2.me/theorems/8b9908be-fcdb-50ab-8d24-32f0282d482f
-- title:
--   Assembly vocabulary: bipartite subgraphs, cut density on a set, good pairs and good layouts
-- statement:
--   Vocabulary for the assembly of the proof of Theorem 1.3 of Muyesser, *Hamiltonicity of mildly pseudorandom regular graphs* (STOC 2027 submission #233).
--
--   Let $G$ be a graph on a finite vertex set $V$ with $n=|V|$, and write $d_G(v,X)$ for the number of neighbours of $v$ in $X$.
--
--   1. **Bipartite subgraph.** For finite sets $X,Y\subseteq V$, $G[X,Y]$ is the graph on $V$ whose edges are the edges of $G$ with one end in $X$ and the other in $Y$.
--   2. **Cut density on a vertex set.** A graph $F$ is $p$-cut-dense on $Q\subseteq V$ if
--   $$e_F(S,Q\setminus S)\ \ge\ p\,|S|\,|Q\setminus S|\qquad\text{for every } S\subseteq Q .$$
--   3. **Centred biadjacency matrix.** For $c\in\mathbb R$, $A[U,W]-cJ$ is the $U\times W$ matrix with entry $1-c$ on edges and $-c$ on non-edges.
--   4. **Good pair.** Disjoint sets $X,Y$ with $|X|=|Y|$ form a good pair with parameters $D,\delta$ if $G[X,Y]$ is $\frac{\delta D}{5|X|}$-cut-dense on $X\cup Y$ and every vertex $v\in V$ satisfies
--   $$\bigl|d_G(v,X)-D\bigr|\le \tfrac{\delta}{100}D,\qquad \bigl|d_G(v,Y)-D\bigr|\le \tfrac{\delta}{100}D .$$
--   5. **Layout.** A layout consists of the reservoir blocks $R_C,R_U,R_V$, the flexible pair $Q_1,Q_2$, the terminal blocks $A_0,A_1,B_0,B_1$ and layers $C_1,C_2,\dots$.
--   6. **Good layout.** For a $d$-regular $G$ and block sizes $s,m_R,m_Q,m,h$ and number of layers $T$, a layout is good if the blocks $R_C,R_U,R_V,Q_1,Q_2,A_0,A_1,B_0,B_1,C_1,\dots,C_T$ are pairwise disjoint and have sizes $s,m_R,m_R,m_Q,m_Q,m,h,m,h,m,\dots,m$, and, with $D=md/n$:
--      - $(R_U,R_V)$, $(Q_1,Q_2)$, $(B_0,C_1)$, $(C_i,C_{i+1})$ for $1\le i<T$ and $(C_i,A_0)$ for $1\le i\le T$ are good pairs with parameters $m_Rd/n$, $m_Qd/n$ and $D$ respectively;
--      - every vertex has $d_G(v,R_C)=(1\pm\frac14)\,sd/n$;
--      - every vertex has $d_G(v,A_1),d_G(v,B_1)\le \delta D/200$;
--      - for every $t\le T$ and every vertex $v$, $d_G\bigl(v,A_0\cup B_0\cup C_1\cup\dots\cup C_t\bigr)\ge (1-\delta/10^4)(t+2)D$.
--
--   These are exactly the properties that a uniformly random partition into blocks of the prescribed sizes has with positive probability (Part 1 of the proof of Theorem 1.3, p. 12), and that the deterministic Part 2 of the proof uses.
--
--   **Formalization Note.** Layers are indexed from $1$; `Layout.block` lists the blocks as indices $0,\dots,8$ followed by $C_1,C_2,\dots$ at indices $9,10,\dots$. Neighbour counts use `nbrCount` from `Def_MildHamilton_Main_Spectral`.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, Section 6 (pp. 11-13), Lemma 2.1 (p. 3), Lemma 2.2 (p. 3), Lemma 5.1 (p. 11)

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral

namespace MildHamilton.Main

/-- The bipartite subgraph `G[X, Y]` of `G`: the edges of `G` with one end in `X` and the other in `Y`. -/
def bipGraph {V : Type*} (G : SimpleGraph V) (X Y : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

open Classical in
/-- `F` is `p`-cut-dense on the vertex set `Q`: `e_F(S, Q \ S) ≥ p |S| |Q \ S|` for every `S ⊆ Q`. -/
def CutDenseOn {V : Type*} (F : SimpleGraph V) (Q : Finset V) (p : ℝ) : Prop :=
  ∀ S ⊆ Q, p * (S.card : ℝ) * ((Q \ S).card : ℝ) ≤
    (((S ×ˢ (Q \ S)).filter fun e => F.Adj e.1 e.2).card : ℝ)

open Classical in
/-- The centred biadjacency matrix `A[U, W] − c J`: entry `1 − c` on edges and `−c` on non-edges. -/
noncomputable def centeredBiadj {V : Type*} (G : SimpleGraph V) (c : ℝ) (U W : Finset V) :
    Matrix U W ℝ :=
  fun u w => (if G.Adj (u : V) (w : V) then 1 else 0) - c

/-- A good pair of layers: `X`, `Y` are disjoint of equal size, the bipartite graph `G[X, Y]` is
`δ D / (5 |X|)`-cut-dense on `X ∪ Y`, and every vertex of `G` has `(1 ± δ/100) D` neighbours in `X` and
in `Y`. -/
def GoodPair {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X Y : Finset V) (D δ : ℝ) : Prop :=
  Disjoint X Y ∧ X.card = Y.card ∧
    CutDenseOn (bipGraph G X Y) (X ∪ Y) (δ * D / (5 * (X.card : ℝ))) ∧
    ∀ v : V, |(nbrCount G v X : ℝ) - D| ≤ δ / 100 * D ∧ |(nbrCount G v Y : ℝ) - D| ≤ δ / 100 * D

/-- The blocks of the random partition used in the proof of Theorem 1.3: the reservoir `RC ∪ RU ∪ RV`,
the flexible pair `Q1, Q2`, the terminal layers `A = A0 ∪ A1`, `B = B0 ∪ B1`, and the layers `C i`. -/
structure Layout (V : Type*) where
  RC : Finset V
  RU : Finset V
  RV : Finset V
  Q1 : Finset V
  Q2 : Finset V
  A0 : Finset V
  A1 : Finset V
  B0 : Finset V
  B1 : Finset V
  C : ℕ → Finset V

/-- The blocks in a list: indices `0, …, 8` are the fixed blocks, index `i + 9` is the layer `C (i + 1)`. -/
def Layout.block {V : Type*} (L : Layout V) : ℕ → Finset V
  | 0 => L.RC
  | 1 => L.RU
  | 2 => L.RV
  | 3 => L.Q1
  | 4 => L.Q2
  | 5 => L.A0
  | 6 => L.A1
  | 7 => L.B0
  | 8 => L.B1
  | (i + 9) => L.C (i + 1)

/-- The good properties of a layout, with block sizes `s` (for `RC`), `mR` (for `RU`, `RV`), `mQ` (for
`Q1`, `Q2`), `m` (for `A0`, `B0` and the `T` layers `C 1, …, C T`) and `h` (for `A1`, `B1`), in a
`d`-regular graph on `n = |V|` vertices; `D = m d / n`. -/
structure Layout.IsGood {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (L : Layout V) (d : ℕ) (δ : ℝ)
    (s mR mQ m h T : ℕ) : Prop where
  card_RC : L.RC.card = s
  card_RU : L.RU.card = mR
  card_RV : L.RV.card = mR
  card_Q1 : L.Q1.card = mQ
  card_Q2 : L.Q2.card = mQ
  card_A0 : L.A0.card = m
  card_A1 : L.A1.card = h
  card_B0 : L.B0.card = m
  card_B1 : L.B1.card = h
  card_C : ∀ i ∈ Finset.Icc 1 T, (L.C i).card = m
  disjoint : ∀ i j, i < T + 9 → j < T + 9 → i ≠ j → Disjoint (L.block i) (L.block j)
  pair_R : GoodPair G L.RU L.RV ((mR : ℝ) / Fintype.card V * d) δ
  pair_Q : GoodPair G L.Q1 L.Q2 ((mQ : ℝ) / Fintype.card V * d) δ
  pair_B : GoodPair G L.B0 (L.C 1) ((m : ℝ) / Fintype.card V * d) δ
  pair_C : ∀ i ∈ Finset.Ico 1 T, GoodPair G (L.C i) (L.C (i + 1)) ((m : ℝ) / Fintype.card V * d) δ
  pair_A : ∀ i ∈ Finset.Icc 1 T, GoodPair G (L.C i) L.A0 ((m : ℝ) / Fintype.card V * d) δ
  deg_RC : ∀ v, |(nbrCount G v L.RC : ℝ) - (s : ℝ) / Fintype.card V * d| ≤
    (s : ℝ) / Fintype.card V * d / 4
  deg_A1 : ∀ v, (nbrCount G v L.A1 : ℝ) ≤ δ * ((m : ℝ) / Fintype.card V * d) / 200
  deg_B1 : ∀ v, (nbrCount G v L.B1 : ℝ) ≤ δ * ((m : ℝ) / Fintype.card V * d) / 200
  deg_prefix : ∀ t ≤ T, ∀ v, (1 - δ / 10000) * ((t : ℝ) + 2) * ((m : ℝ) / Fintype.card V * d) ≤
    (nbrCount G v (L.A0 ∪ L.B0 ∪ (Finset.Icc 1 t).biUnion L.C) : ℝ)

end MildHamilton.Main


