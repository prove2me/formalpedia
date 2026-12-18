-- Prove2me | Definitions.hex_14.hex_86.Def_IdentifyControl_KRCover
-- name    : IdentifyControl_KRCover
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T12:18:41.839976+00:00
-- url     : https://prove2.me/theorems/1486d4a7-3628-5bde-9af8-08979ce57476
-- title:
--   Khot–Regev cover construction $H(G,\ell,L)$
-- statement:
--   The composite construction behind Theorem 3.2 of Khot and Regev (the Unique Games Conjecture implies the Strong Unique Games Conjecture).
--
--   Let $G$ be a Unique Games instance with variables $[n]$, alphabet $[N]$ and constraints $e_0,\dots,e_{m-1}$, where $e_j=(u_j,v_j,\pi_j)$ asks for $\pi_j(\ell(u_j))=\ell(v_j)$. Fix integers $\ell,L\ge1$.
--
--   1. **Half-edges.** Every constraint gives two half-edges: $g=2j$ runs from $u_j$ to $v_j$ with permutation $\pi_j$, and $g=2j+1$ runs from $v_j$ to $u_j$ with $\pi_j^{-1}$. Write $\mathrm{src}(g)$, $\mathrm{tgt}(g)$, $\pi_g$. For a variable $u$, $\mathrm{Hl}(u)$ lists the half-edges leaving $u$ in increasing order and $\deg u$ is its length.
--   2. **Copies and slots.** Put $D=2\ell m$. Each half-edge $h$ is a copy of its source $u=\mathrm{src}(h)$; slot $i\in[D]$ of the copy points to the half-edge $\mathrm{Hl}(u)[\,i \bmod \deg u\,]$.
--   3. **Vertices.** The vertices of the new instance are the pairs $x=(h,s)$ with $h\in[2m]$ and $s\in[D]^L$, numbered $0,\dots,2m\,D^L-1$. The half-edge of slot $j\in[L]$ of $x$ is $\mathrm{sl}(x,j)=\mathrm{Hl}(\mathrm{src}\,h)[\,s_j \bmod \deg(\mathrm{src}\,h)\,]$.
--   4. **Constraints.** For every ordered pair of distinct vertices $x_1\ne x_2$ and slots $j_1,j_2$ with $\mathrm{tgt}(\mathrm{sl}(x_1,j_1))=\mathrm{tgt}(\mathrm{sl}(x_2,j_2))$ there is the constraint $(x_1,x_2,\ \pi_{g_2}^{-1}\circ\pi_{g_1})$, where $g_i=\mathrm{sl}(x_i,j_i)$.
--
--   The result $H(G,\ell,L)$ has alphabet $[N]$, $2m\,D^L$ variables and no constraint from a variable to itself. Step 1 is the bipartite double cover of Lemma 3.3, step 2 the left-degree regularisation of Lemma 3.4 (with $\ell$ playing the role of its constant), step 3 the $L$-fold left product of Lemma 3.6, and step 4 the passage to a non-bipartite instance on the left side of Lemma 3.8.
--
--   **Formalization Note** The vertex number $x$ is decoded into $(h,s)$ by `finProdFinEquiv` and `finFunctionFinEquiv`; the bipartite intermediate instances of Khot and Regev are not built separately.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 3, proof of Theorem 3.2 (pp. 6-8): Lemmas 3.3, 3.4, 3.6, 3.8 composed

import Mathlib
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity

set_option autoImplicit false

/-!
# The Khot–Regev cover construction (proof of Theorem 3.2)

Khot and Regev (J. Comput. Syst. Sci. 74 (2008), §3, Lemmas 3.3, 3.4, 3.6, 3.8) turn a Unique Games
instance `G` into an instance for the Strong Unique Games Conjecture by a chain of elementary
transformations. This file defines the composite construction `H G ℓ L`:

* every constraint `(u, v, π)` gives two *half-edges*, `g = 2j` from `u` to `v` with permutation `π`
  and `g = 2j + 1` from `v` to `u` with `π⁻¹`; the half-edges leaving `u` are listed in increasing
  order as `Hl G u` (the bipartite double cover, Lemma 3.3);
* each half-edge `h` gives a *copy* of its source `u`, with `D = 2ℓm` slots, slot `i` pointing to the
  half-edge `Hl G u [i mod deg u]` (left-degree regularisation, Lemma 3.4);
* a vertex of `H` is a copy `h` together with a tuple `s ∈ [D]^L` of slots (Lemma 3.6), encoded as a
  number below `2m · D^L`;
* two distinct vertices `x₁ ≠ x₂` are joined, for every pair of their slots `j₁, j₂` whose
  half-edges have the same target, by the constraint `hp g₁ ⬝ (hp g₂)⁻¹` (the non-bipartite
  instance on the left side, Lemma 3.8).
-/

namespace IdentifyControl.KR.Cover

section construction
variable (G : UGInst)

/-- number of constraints -/
abbrev M : ℕ := G.edges.length

/-- the constraint underlying a half-edge `g = 2j + b` -/
def hj (g : Fin (2 * M G)) : Fin (M G) := ⟨g.val / 2, by have := g.isLt; omega⟩

/-- the source of a half-edge -/
def hsrc (g : Fin (2 * M G)) : Fin G.n :=
  if g.val % 2 = 0 then (G.edges.get (hj G g)).1 else (G.edges.get (hj G g)).2.1

/-- the target of a half-edge -/
def htgt (g : Fin (2 * M G)) : Fin G.n :=
  if g.val % 2 = 0 then (G.edges.get (hj G g)).2.1 else (G.edges.get (hj G g)).1

/-- the permutation of a half-edge (the constraint's permutation, inverted on reversed half-edges) -/
def hp (g : Fin (2 * M G)) : Equiv.Perm (Fin G.N) :=
  if g.val % 2 = 0 then (G.edges.get (hj G g)).2.2 else (G.edges.get (hj G g)).2.2.symm

/-- the half-edges leaving `u`, in increasing order -/
def Hl (u : Fin G.n) : List (Fin (2 * M G)) := (List.finRange (2 * M G)).filter fun g => hsrc G g = u

/-- degree of `u` -/
def dg (u : Fin G.n) : ℕ := (Hl G u).length

lemma dg_pos (h : Fin (2 * M G)) : 0 < dg G (hsrc G h) :=
  List.length_pos_of_mem (a := h) (by simp [Hl])

variable (ℓ L : ℕ)

/-- the number of slots of a copy -/
def D : ℕ := 2 * ℓ * M G

/-- the `j`-th slot of the vertex `(h, s)`: the half-edge `Hl (src h) [s_j mod deg (src h)]` -/
def slot (h : Fin (2 * M G)) (s : Fin L → Fin (D G ℓ)) (j : Fin L) : Fin (2 * M G) :=
  (Hl G (hsrc G h)).get ⟨(s j).val % dg G (hsrc G h), Nat.mod_lt _ (dg_pos G h)⟩

/-- number of vertices of the new instance -/
abbrev nX : ℕ := 2 * M G * D G ℓ ^ L

/-- decoding a vertex number into a copy and a slot tuple -/
def dec : Fin (nX G ℓ L) ≃ Fin (2 * M G) × (Fin L → Fin (D G ℓ)) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)

/-- the half-edge of slot `j` of vertex `x` -/
def sl (x : Fin (nX G ℓ L)) (j : Fin L) : Fin (2 * M G) := slot G ℓ L (dec G ℓ L x).1 (dec G ℓ L x).2 j

/-- the edge condition: distinct vertices whose slots `j₁, j₂` point to the same target -/
def cnd (x1 : Fin (nX G ℓ L)) (j1 : Fin L) (x2 : Fin (nX G ℓ L)) (j2 : Fin L) : Bool :=
  decide (x1 ≠ x2) && decide (htgt G (sl G ℓ L x1 j1) = htgt G (sl G ℓ L x2 j2))

/-- the permutation of the new constraint -/
def eperm (x1 : Fin (nX G ℓ L)) (j1 : Fin L) (x2 : Fin (nX G ℓ L)) (j2 : Fin L) :
    Equiv.Perm (Fin G.N) :=
  (hp G (sl G ℓ L x1 j1)).trans (hp G (sl G ℓ L x2 j2)).symm

/-- the constraints of the new instance -/
def edgesH : List (Fin (nX G ℓ L) × Fin (nX G ℓ L) × Equiv.Perm (Fin G.N)) :=
  (List.finRange (nX G ℓ L)).flatMap fun x1 => (List.finRange L).flatMap fun j1 =>
    (List.finRange (nX G ℓ L)).flatMap fun x2 =>
      ((List.finRange L).filter fun j2 => cnd G ℓ L x1 j1 x2 j2).map fun j2 =>
        (x1, x2, eperm G ℓ L x1 j1 x2 j2)

/-- the Strong Unique Games instance built from `G` -/
def H : UGInst := ⟨nX G ℓ L, G.N, edgesH G ℓ L⟩

end construction

end IdentifyControl.KR.Cover


