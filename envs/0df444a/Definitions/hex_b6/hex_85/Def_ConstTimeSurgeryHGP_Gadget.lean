-- Prove2me | Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget
-- name    : ConstTimeSurgeryHGP_Gadget
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:27.861575+00:00
-- url     : https://prove2.me/theorems/b685ee9b-49ab-59fe-a982-cf776bc9ec71
-- title:
--   Boundary Cheeger constant, relative expansion, surgery gadget conditions and fast surgery conditions
-- statement:
--   Let $C_\bullet$ be a two-term complex $C_1\to C_0$ and let $G_\bullet=G_1\xrightarrow{\partial_{G,1}}G_0\xrightarrow{\partial_{G,0}}G_{-1}$ be a three-term complex with a chain map $g:G_\bullet\to C_\bullet$, and let $L\in C_1$.
--
--   **Definition 1.** The boundary Cheeger constant of $\partial_{G,1}$ is at least $1$ when $|\partial_{G,1}v|\ge\min(|v|,\dim G_1-|v|)$ for every $v\in G_1$.
--
--   **Definition 5.** For $P$ a set of basis vectors of $G_1$, $S(v)$ the support of $v$ and an integer $t$, the relative Cheeger constant $\beta_t(\partial_{G,1},P)$ is at least $1$ when $|\partial_{G,1}v|\ge\min(t,|S(v)\cap P|,|P\setminus S(v)|)$ for every $v\in G_1$.
--
--   **Gadget conditions** (the conditions of the quoted gauging/homological measurement result, Lemma 1, for $L$):
--
--   1. $\partial_{G,1}$ has boundary Cheeger constant at least $1$;
--   2. $H_0(G_\bullet)=0$ and $H_{-1}(G_\bullet)=0$;
--   3. $\dim H_1(G_\bullet)=1$, the only nonzero element of $H_1(G_\bullet)=\ker\partial_{G,1}$ is the all-ones vector $\mathbf 1$ of $G_1$, and $g_1(\mathbf 1)=L$;
--   4. the row and column weights of $\partial_{G,1}$, $\partial_{G,0}$ and $g_0$ are at most a constant $w$, and $g_1$ is $1$-sparse (row and column weights at most $1$);
--   5. $\dim G_1+\dim G_0+\dim G_{-1}\le s(|L|)$ for a size function $s$ (the paper's $O(|L|\log^3|L|)$).
--
--   **Fast surgery conditions** (the conditions of the quoted fast surgery result, Lemma 2) for a CSS code $Q_\bullet$, chain maps $f[i]:A[i]_\bullet\to Q_\bullet$ and a natural number $d$:
--
--   1. the compacted code $\mathrm{CC}_\bullet$ has $d_1(\mathrm{CC}_\bullet)\ge d$ and $d^1(\mathrm{CC}_\bullet)\ge d$;
--   2. each $A[i]_\bullet$ has meta-check distance $d^1(A[i]_\bullet)\ge d$;
--   3. for distinct standard basis vectors $u\ne v$ of $A[i]_1$, the vectors $f[i]_1(u)$ and $f[i]_1(v)$ have disjoint supports in $Q_1$.
--
--   Finally, the map $H_k(C_\bullet)\to H_k(\operatorname{cone}(f))$ induced by the inclusion is **surjective** when every $k$-cycle of the cone is homologous to $(0,x)$ for a $k$-cycle $x$ of $C_\bullet$, and its **kernel** is described by a predicate $K$ when a $k$-cycle $x$ of $C_\bullet$ becomes a boundary in the cone exactly when $K(x)$.
--
--   The gadget conditions are the hypotheses of the mission's theorems; the fast surgery conditions are its conclusions.
--
--   **Formalization Note** "$\beta\ge1$" is stated as the inequality for all $v$, not through a maximum. `BlockSparse M p q w` bounds the row and column weights of the block of `M` from degree $q$ to degree $p$. `IsMeasurementGadget g L w` bundles three-termness and conditions 1-4; condition 5 is `GadgetCond5 G L s` with an explicit function `s` in place of the $O(\cdot)$ bound. `mappedCells g` is the set of basis vectors of $G_1$ with nonzero image under $g_1$.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Lemma 1 conditions 1-5 and Definition 1 (eq. (14)), p. 7; Lemma 2 conditions 1-3 and eq. (16), p. 8; Definition 5 (eq. (A25)), p. 24

import Mathlib
import Definitions.hex_15.hex_4b.Def_ConstTimeSurgeryHGP_MappingCone
import Definitions.hex_fb.hex_61.Def_ConstTimeSurgeryHGP_TensorProduct

/-!
Boundary Cheeger constant (Definition 1), relative expansion (Definition 5), the conditions
1-5 of the quoted gauging/homological measurement result (Lemma 1), the fast surgery
conditions 1-3 of the quoted fast hypergraph surgery result (Lemma 2), and the maps on
homology induced by the inclusion `C• ⊆ cone(f)` (arXiv:2603.02157v1, pp. 6-8, 24).
-/

namespace ConstTimeSurgeryHGP

open BasedComplex

/-- `C•` is a two-term complex `C_1 → C_0` (a classical code, or a factor of a hypergraph
product code). -/
def IsTwoTerm (C : BasedComplex) : Prop :=
  C.ConcentratedIn {1, 0}

/-- `G•` is a three-term complex `G_1 → G_0 → G_{-1}` (vertices, edges, faces). -/
def IsThreeTerm (G : BasedComplex) : Prop :=
  G.ConcentratedIn {1, 0, -1}

/-- The block of a matrix `M : A → C` from degree `q` to degree `p` is `w`-sparse: every row
(a basis cell of `C_p`) and every column (a basis cell of `A_q`) of that block has at most `w`
nonzero entries. -/
def BlockSparse {A C : BasedComplex} (M : Matrix C.Cell A.Cell (ZMod 2)) (p q : ℤ)
    (w : ℕ) : Prop :=
  (∀ c, C.deg c = p → (Finset.univ.filter fun a => A.deg a = q ∧ M c a ≠ 0).card ≤ w) ∧
  (∀ a, A.deg a = q → (Finset.univ.filter fun c => C.deg c = p ∧ M c a ≠ 0).card ≤ w)

/-- Definition 1 with `β(∂_{G,1}) ≥ 1`: for every `v ∈ G_1`,
`|∂_{G,1} v| ≥ min(|v|, dim G_1 − |v|)` (eq. (14)). -/
def CheegerAtLeastOne (G : BasedComplex) : Prop :=
  ∀ v, G.IsChain 1 v → min (wt v) (G.dimAt 1 - wt v) ≤ wt (G.bd.mulVec v)

/-- Definition 5 with `β_t(∂_{G,1}, P) ≥ 1`: for every `v ∈ G_1`,
`|∂_{G,1} v| ≥ min(t, |S(v) ∩ P|, |P ∖ S(v)|)` (eq. (A25)). -/
def RelExpansionAtLeastOne (G : BasedComplex) (P : Finset G.Cell) (t : ℕ) : Prop :=
  ∀ v, G.IsChain 1 v →
    min t (min ((supp v ∩ P).card) ((P \ supp v).card)) ≤ wt (G.bd.mulVec v)

/-- The basis cells of `G_1` that `g_1` maps to a nonzero vector (Proposition 7's `P_i`). -/
def mappedCells {G C : BasedComplex} (g : ChainMap G C) : Finset G.Cell :=
  Finset.univ.filter fun u => G.deg u = 1 ∧ ∃ c, g.mat c u ≠ 0

/-- Gadget condition 2: `H_0(G•) = 0` and `H_{-1}(G•) = 0`. -/
def GadgetCond2 (G : BasedComplex) : Prop :=
  G.HomologyVanishes 0 ∧ G.HomologyVanishes (-1)

/-- Gadget condition 3 for the operator `L`: `H_1(G•) = ker ∂_{G,1}` is one-dimensional,
its only nonzero element is the all-ones vector `1` of `G_1`, and `g_1(1) = L`. -/
def GadgetCond3 {G C : BasedComplex} (g : ChainMap G C) (L : C.Cell → ZMod 2) : Prop :=
  (∃ a, G.deg a = 1) ∧
    (∀ v, G.IsChain 1 v → (G.bd.mulVec v = 0 ↔ v = 0 ∨ v = G.onesAt 1)) ∧
    g.mat.mulVec (G.onesAt 1) = L

/-- Gadget condition 4 with sparsity constant `w`: the row and column weights of
`∂_{G,1}`, `∂_{G,0}` and `g_0` are at most `w`, and `g_1` is 1-sparse. -/
def GadgetCond4 {G C : BasedComplex} (g : ChainMap G C) (w : ℕ) : Prop :=
  BlockSparse G.bd 0 1 w ∧ BlockSparse G.bd (-1) 0 w ∧ BlockSparse g.mat 0 0 w ∧
    BlockSparse g.mat 1 1 1

/-- Gadget condition 5 with an explicit size function `s` in place of
`O(|L| log³ |L|)`: `dim G_1 + dim G_0 + dim G_{-1} ≤ s(|L|)`. -/
def GadgetCond5 (G : BasedComplex) {C : BasedComplex} (L : C.Cell → ZMod 2) (s : ℕ → ℕ) :
    Prop :=
  G.dimAt 1 + G.dimAt 0 + G.dimAt (-1) ≤ s (wt L)

/-- Conditions 1-4 of the quoted Lemma 1 for a three-term gadget `g : G• → C•` measuring
`L`, with sparsity constant `w`. -/
def IsMeasurementGadget {G C : BasedComplex} (g : ChainMap G C) (L : C.Cell → ZMod 2)
    (w : ℕ) : Prop :=
  IsThreeTerm G ∧ CheegerAtLeastOne G ∧ GadgetCond2 G ∧ GadgetCond3 g L ∧ GadgetCond4 g w

/-- Fast surgery condition 1: the compacted code `CC• = cone(Σ_i f′[i])` has 1-systolic and
1-cosystolic distance at least `d`. -/
def FastSurgeryCond1 {t : ℕ} {Q : BasedComplex} {A : Fin t → BasedComplex}
    (f : ∀ i, ChainMap (A i) Q) (d : ℕ) : Prop :=
  (d : ℕ∞) ≤ (compactedCode f).sysDist 1 ∧ (d : ℕ∞) ≤ (compactedCode f).cosysDist 1

/-- Fast surgery condition 2 for one ancilla complex: its meta-check distance, the
1-cosystolic distance `d^1(A•)` (eq. (16)), is at least `d`. -/
def FastSurgeryCond2 (A : BasedComplex) (d : ℕ) : Prop :=
  (d : ℕ∞) ≤ A.cosysDist 1

/-- Fast surgery condition 3 for one chain map `f : A• → Q•`: for distinct standard basis
vectors `u ≠ v` of `A_1`, `f_1(u)` and `f_1(v)` are supported on disjoint indices of `Q_1`. -/
def FastSurgeryCond3 {A Q : BasedComplex} (f : ChainMap A Q) : Prop :=
  ∀ u v, A.deg u = 1 → A.deg v = 1 → u ≠ v → ∀ q, f.mat q u = 0 ∨ f.mat q v = 0

/-- The map `H_k(C•) → H_k(cone(f))` induced by the inclusion `C• ⊆ cone(f)` is surjective:
every `k`-cycle of `cone(f)` is homologous to the image of a `k`-cycle of `C•`. -/
def InclHomologySurjective {A C : BasedComplex} (f : ChainMap A C) (k : ℤ) : Prop :=
  ∀ z, (cone f).IsCycle k z → ∃ x, C.IsCycle k x ∧ (cone f).IsBoundary k (z + inclVec f x)

/-- The kernel of the map `H_k(C•) → H_k(cone(f))` induced by the inclusion is described by
`K`: a `k`-cycle `x` of `C•` becomes a boundary in `cone(f)` iff `K x`. -/
def InclHomologyKernel {A C : BasedComplex} (f : ChainMap A C) (k : ℤ)
    (K : (C.Cell → ZMod 2) → Prop) : Prop :=
  ∀ x, C.IsCycle k x → ((cone f).IsBoundary k (inclVec f x) ↔ K x)

end ConstTimeSurgeryHGP


