-- Prove2me | Definitions.hex_ec.hex_d4.Def_FermiLindbladLearn_Geometry
-- name    : FermiLindbladLearn_Geometry
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:05.318465+00:00
-- url     : https://prove2.me/theorems/ecd4091a-1e63-5ad8-bbd1-7d32c6ca7a93
-- title:
--   Mode graphs, $\mathbb L^{\mathrm{geo}}_{k,r}$, Assumption 6.1, $W(S)$, Definition 6.8, $V(R)$, $\tau$, $n_{k,R}$, $B_{k,R}$, Assumption C.1
-- statement:
--   Geometry on a known mode graph $G$: diameters, set distances and balls $B_R(S)$ ($B_R(\emptyset)=\emptyset$, $\mathrm{diam}(\emptyset)=0$) via extended graph distances ($\infty$ across components), maximum degree, the geometric subcone $\mathbb L^{\mathrm{geo}}_{k,r}$ (and its version with supports inside a region $B$), geometrically $(k,r)$-local decompositions, learning regions, Assumption 6.1 (marker cores in $B_{4r+3}(S)$ at distance $>r$ from $S$ and from each other), the extended block $W(S)$ (65), the term strengths $\ell_e=\|\mathcal L_e^\dagger\|_{2\to2}$ and the exponential-tail bound of Definition 6.8, $V(R)=\max_u|B_R(\{u\})|$, $\tau(U,V)$, $n_{k,R}$, $B_{k,R}=C_k\sum_{t=0}^{k-1}\binom{V(R)}{t}3^t$ (107), Assumption C.1 (scale-dependent markers and a supplied coloring of the blocks $W(S)$ with $K_{\mathrm{col}}$ colors), and the nearest-neighbour torus $(\mathbb Z/M\mathbb Z)^D$ on $m=M^D$ modes.
--
--   **Formalization Note** Definition 6.8's bound is required for every integer $R\ge0$; since diameters are integers this is equivalent to every real $R\ge0$. The torus is transported to `Fin (M^D)` along a supplied bijection of the sites.
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Section 6.1, pp. 18–19; eq. (65), p. 19; Definition 6.8, p. 24; Appendix C, pp. 37–39; Corollary 6.9, p. 24

import Mathlib
import Definitions.hex_a1.hex_66.Def_FermiLindbladLearn_Generator

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

/-!
# Mode graphs, the geometric subcone, marker packing and exponential tails

Möbus, Stilck França, Rouzé, arXiv:2610.00448v1: Section 6.1 (pp. 18–19: `dist_G`, `B_R(S)`,
`diam_G`, `L^{geo}_{k,r}`, Assumption 6.1), eq. (65) (p. 19), Definition 6.8 (p. 24), Appendix C
(pp. 37–39: `V(R)`, Assumption C.1, `τ(U,V)`, `n_{k,R}`, `B_{k,R}`).

Distances are the extended graph distances `SimpleGraph.edist` (value `⊤` between different
connected components), so a set meeting two components has infinite diameter and is never
"of diameter `≤ r`".
-/

noncomputable section

namespace FermiLindbladLearn

open LindbladTolerant.Testing

variable {m : ℕ}

/-- `diam_G(e) ≤ r` (`diam_G(∅) = 0`). -/
def DiamLE (G : SimpleGraph (Fin m)) (e : Finset (Fin m)) (r : ℕ) : Prop :=
  ∀ u ∈ e, ∀ v ∈ e, G.edist u v ≤ (r : ℕ∞)

/-- `diam_G(e) ≥ R` (some pair of modes of `e` at distance at least `R`). -/
def DiamGE (G : SimpleGraph (Fin m)) (e : Finset (Fin m)) (R : ℕ) : Prop :=
  ∃ u ∈ e, ∃ v ∈ e, (R : ℕ∞) ≤ G.edist u v

/-- `dist_G(U, V) = min_{u ∈ U, v ∈ V} dist_G(u, v)` (`⊤` if one set is empty). -/
def setEDist (G : SimpleGraph (Fin m)) (U V : Finset (Fin m)) : ℕ∞ :=
  ⨅ u ∈ U, ⨅ v ∈ V, G.edist u v

/-- The ball `B_R(S) = {v : dist_G(v, S) ≤ R}`, `B_R(∅) = ∅`. -/
def ball (G : SimpleGraph (Fin m)) (R : ℕ) (S : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter (fun v => ∃ u ∈ S, G.edist v u ≤ (R : ℕ∞))

/-- The maximum degree of `G` is at most `Δ`. -/
def MaxDegLE (G : SimpleGraph (Fin m)) (Δ : ℕ) : Prop :=
  ∀ v : Fin m, (G.neighborFinset v).card ≤ Δ

/-- `L ∈ L^{geo}_{k,r}`: `L` has a local PSD decomposition (Definition 3.1) whose nonzero terms
have `diam_G(e) ≤ r` (p. 19); validity (membership in `L_k`) is included. -/
def InLgeo (G : SimpleGraph (Fin m)) (k r : ℕ) (L : SOp m) : Prop :=
  ∃ D : Decomp m, IsWitness k D ∧ (∀ e, D.term e ≠ 0 → DiamLE G e r) ∧ gen D = L

/-- As `InLgeo`, with every nonzero term moreover supported inside the region `B`
(Corollary 8.3: supports `e ⊆ B_in`). -/
def InLgeoOn (G : SimpleGraph (Fin m)) (k r : ℕ) (B : Finset (Fin m)) (L : SOp m) : Prop :=
  ∃ D : Decomp m, IsWitness k D ∧ (∀ e, D.term e ≠ 0 → DiamLE G e r ∧ e ⊆ B) ∧ gen D = L

/-- The decomposition is geometrically `(k, r)`-local: every nonzero term has `|e| ≤ k` and
`diam_G(e) ≤ r` (Theorem 6.5 hypothesis). -/
def GeoLocal (G : SimpleGraph (Fin m)) (k r : ℕ) (D : Decomp m) : Prop :=
  IsWitness k D ∧ ∀ e, D.term e ≠ 0 → DiamLE G e r

/-- The learning regions: nonempty `S` with `|S| ≤ k` and `diam_G(S) ≤ r`. -/
def IsRegion (G : SimpleGraph (Fin m)) (k r : ℕ) (S : Finset (Fin m)) : Prop :=
  S.Nonempty ∧ S.card ≤ k ∧ DiamLE G S r

/-- Assumption 6.1 (geometric finite-range marker packing) for a marker assignment
`X S i` (`i ∈ {1,2,3}`, single-mode cores): for every learning region `S`, every marker lies in
`B_{4r+3}(S)`, `dist_G(S, X_i) > r` and `dist_G(X_i, X_j) > r` for `i ≠ j`. (The degree bound of
the assumption is the separate hypothesis `MaxDegLE G Δ`.) -/
def MarkerPacking (G : SimpleGraph (Fin m)) (k r : ℕ) (X : Finset (Fin m) → Fin 3 → Fin m) :
    Prop :=
  ∀ S, IsRegion G k r S → ∀ i : Fin 3,
    X S i ∈ ball G (4 * r + 3) S ∧ (r : ℕ∞) < setEDist G S {X S i} ∧
      ∀ j : Fin 3, j ≠ i → (r : ℕ∞) < G.edist (X S i) (X S j)

/-- The extended block `W(S) = S ∪ X₁(S) ∪ X₂(S) ∪ X₃(S)`, eq. (65). -/
def Wblock (X : Finset (Fin m) → Fin 3 → Fin m) (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ Finset.univ.image (X S)

/-- The local term strength `ℓ_e = ‖L_e†‖_{2→2}` (Definition 6.8). -/
def ellTerm (D : Decomp m) (e : Finset (Fin m)) : ℝ := norm22 (adjHS (D.term e))

/-- Definition 6.8: the exponential-tail bound with parameters `ᾱ, μ`:
`a(R) = max_u Σ_{e ∋ u, diam_G(e) ≥ R} ℓ_e ≤ ᾱ e^{−μR}` for every `R ≥ 0` (integer `R`
suffices, since diameters are integers). -/
def ExpTail (G : SimpleGraph (Fin m)) (D : Decomp m) (abar μ : ℝ) : Prop :=
  ∀ R : ℕ, ∀ u : Fin m,
    ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin m) => u ∈ e ∧ DiamGE G e R), ellTerm D e ≤
      abar * Real.exp (-μ * R)

/-- The maximal ball volume `V(R) = max_u |B_R({u})|` (Appendix C, p. 37). -/
def Vball (G : SimpleGraph (Fin m)) (R : ℕ) : ℕ :=
  Finset.univ.sup (fun u : Fin m => (ball G R {u}).card)

/-- `τ(U, V) = Σ_{e : e ∩ U ≠ ∅, e ∩ V ≠ ∅} ℓ_e` (p. 38). -/
def tauStr (D : Decomp m) (U V : Finset (Fin m)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Finset (Fin m) => ¬ Disjoint e U ∧ ¬ Disjoint e V),
    ellTerm D e

/-- `n_{k,R}`: the number of allowed coordinates of `(h, G)` with nonempty support of size
`≤ k` and diameter `≤ R` (p. 38). -/
def nkR (G : SimpleGraph (Fin m)) (k R : ℕ) : ℕ :=
  ((hIdx m k).filter (fun A => DiamLE G (suppF A) R)).card +
    ((GIdx m k).filter (fun p => DiamLE G (suppF2 p.1 p.2) R)).card

/-- `B_{k,R} = C_k Σ_{t=0}^{k−1} binom(V(R), t) 3^t`, eq. (107), for the constant `C_k`. -/
def BkR (Ck : ℝ) (G : SimpleGraph (Fin m)) (k R : ℕ) : ℝ :=
  Ck * ∑ t ∈ Finset.range k, ((Vball G R).choose t : ℝ) * 3 ^ t

/-- Assumption C.1 (scale-dependent marker access) at integer scales `R, L ≥ 1` for a marker
assignment `X` and a supplied coloring `col` of the extended blocks with `K` colors: every region
`S` (nonempty, `|S| ≤ k`, `diam_G(S) ≤ R`) has `dist_G(S, X_i) ≥ L` and `dist_G(X_i, X_j) ≥ L`
(`i ≠ j`), and blocks `W(S) ≠ W(S')` of the same color share no modes. (The pair-block frame on
every `W(S)` is the access model of the protocols.) -/
def AssumptionC1 (G : SimpleGraph (Fin m)) (k R L : ℕ) (X : Finset (Fin m) → Fin 3 → Fin m)
    (K : ℕ) (col : Finset (Fin m) → Fin K) : Prop :=
  (∀ S, IsRegion G k R S → ∀ i : Fin 3, (L : ℕ∞) ≤ setEDist G S {X S i} ∧
      ∀ j : Fin 3, j ≠ i → (L : ℕ∞) ≤ G.edist (X S i) (X S j)) ∧
  ∀ S S', IsRegion G k R S → IsRegion G k R S' → S ≠ S' → col S = col S' →
    Disjoint (Wblock X S) (Wblock X S')

/-- The nearest-neighbour graph of the periodic lattice `(ℤ/Mℤ)^D` on `m = M^D` modes
(Corollary 6.9), transported to `Fin (M^D)` along a bijection `ι` of the sites: two sites are
adjacent iff they differ in exactly one coordinate, by `±1` modulo `M`. -/
def torusAdj (M D : ℕ) (x y : Fin D → ZMod M) : Prop :=
  x ≠ y ∧ ∃ c : Fin D, (∀ c' : Fin D, c' ≠ c → x c' = y c') ∧ (y c = x c + 1 ∨ x c = y c + 1)

/-- The torus graph `(ℤ/Mℤ)^D` on `Fin m` through the site bijection `ι` (`fromRel` adds nothing:
the relation is already symmetric and irreflexive). -/
def torusGraph (M D : ℕ) (ι : Fin m ≃ (Fin D → ZMod M)) : SimpleGraph (Fin m) :=
  SimpleGraph.fromRel (fun u v => torusAdj M D (ι u) (ι v))

end FermiLindbladLearn


