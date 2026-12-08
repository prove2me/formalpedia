-- Prove2me | Definitions.hex_3d.hex_b8.Def_ColourApproxDecode_Lattice
-- name    : ColourApproxDecode_Lattice
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:41:01.332667+00:00
-- url     : https://prove2.me/theorems/3db88e1a-714f-5fcf-a58b-f6a3faf27882
-- title:
--   The infinite triangular lattice: error-sets, syndromes, approximate decodings, diameter, monochromatic rows; the bounded and the reduced colour code
-- statement:
--   The dual lattice of the colour code (Section 1.2, p. 3): checks are the nodes $(u,v)\in\mathbb Z^2$ of the triangular lattice in the paper's axes (horizontal, and $60^\circ$ up-right), data qubits are its triangular faces (the published up triangle $(u,v),(u+1,v),(u,v+1)$ and down triangle $(u+1,v),(u,v+1),(u+1,v+1)$). Code capacity with X-errors only (p. 2): an **error-set** is a finite set of faces, its weight is its size, and its **syndrome** is the set of nodes lying in an odd number of its faces (the defects). $E$ **generates** $S$ if its syndrome is $S$; $S$ is a syndrome if some finite $E$ generates it; $E$ is a **minimum weight decoding** of $S$ if it generates $S$ and no generating set is smaller; $E$ is a **$(1+\varepsilon)$-approximate decoding** if it generates $S$ and $|E|\le(1+\varepsilon)|E_0|$ for every $E_0$ generating $S$ (equivalently $|E|\le(1+\varepsilon)\mathrm{OPT}$).
--
--   The lattice distance is $\max(|\Delta u|,|\Delta v|,|\Delta u+\Delta v|)$ and the **diameter** of a set of defects is the largest distance between two of them. Node colours are $(u+2v)\bmod 3$; the level lines of $u+2v$, $u-v$, $2u+v$ (and their negatives) are monochromatic **rows** (Figure 5), the directions of the sides of the triangular code.
--
--   **Bounded colour code** (Section 6): the order-$k$ triangular colour code (distance $d=2k+1$) with the published checks and qubits; its syndrome is the lattice syndrome restricted to its checks. The X-stabilizers are the $\mathbb F_2$-span of the stars (qubits containing a check). **Reduced colour code** (p. 11): the infinite lattice with the nodes of qubits of $T$ that are not checks of $T$ removed; its syndrome is the lattice syndrome off the removed nodes.
-- source:
--   Mark Walters, Approximately Decoding the Colour Code, arXiv:2606.18035v1, Section 1.2 (p. 3), Section 2 (pp. 3-4), Section 6 and Figure 4 (pp. 10-11), Figure 5 (p. 12)

import Mathlib
import Definitions.hex_5f.hex_89.Def_QECDecodingHardness_AllThree_lattice_coordinates

set_option autoImplicit false

/-!
# The infinite triangular lattice, error-sets, syndromes and the bounded colour code

Mark Walters, *Approximately Decoding the Colour Code*, arXiv:2606.18035v1, Section 1.2 (p. 3),
Section 2 (pp. 3-4), Section 6 (pp. 10-11) and Figure 5 (p. 12).

**Formalization Note.**
* Dual lattice (p. 3): checks are the nodes `ℤ × ℤ` of the triangular lattice in the paper's
  coordinates (the horizontal axis and the axis `60°` up and to the right, p. 4); data qubits
  (errors) are its triangular faces. The faces are the published
  `QECDecodingHardness.AllThree.Triangle`s with `triangleVertices`: the up triangle based at
  `(u, v)` has nodes `(u, v), (u+1, v), (u, v+1)`, the down triangle has nodes
  `(u+1, v), (u, v+1), (u+1, v+1)`.
* Code capacity, X-errors only (p. 2): an error-set is a finite set of faces; its weight is its
  cardinality; a node is a defect iff it lies in an odd number of the errors (p. 3). The syndrome is
  the finite set of defects.
* `OPT` is never named: "`|E| ≤ (1 + ε) OPT`" is stated as `|E| ≤ (1 + ε)|E₀|` for every `E₀`
  generating the same syndrome, which is equivalent because the minimum of a nonempty set of
  natural numbers is attained.
* Lattice distance (graph distance of the triangular lattice, whose edges are the directions
  `(1,0)`, `(0,1)`, `(1,-1)`): `max(|Δu|, |Δv|, |Δu + Δv|)`. The diameter of a syndrome is the
  largest distance between two of its defects (`0` for at most one defect).
* Node colour `(u + 2v) mod 3`: every face has one node of each colour. The lines `u + 2v = c`,
  `u - v = c` and `2u + v = c` are monochromatic ("rows", Figure 5); they are the directions of
  the three sides of the triangular code.
* Bounded code (Section 6): the published triangular 6.6.6 colour code of order `k` (distance
  `d = 2k + 1`): checks `colorChecks k`, qubits `colorQubits k`. Its syndrome is the infinite
  lattice syndrome restricted to the checks. The reduced colour code (p. 11) is the infinite lattice
  with the non-check nodes of the qubits of `T` removed (no parity constraint there); every other
  node, also those further out, stays a check.
-/

noncomputable section

namespace ColourApproxDecode

open QECDecodingHardness.AllThree

/-- A node (check) of the infinite triangular lattice. -/
abbrev Node := Point

/-- A triangular face (an error location, a data qubit) of the infinite triangular lattice. -/
abbrev Tri := Triangle

/-- The three nodes of a face. -/
def verts (t : Tri) : Finset Node := triangleVertices t

/-- The number of errors of `E` that contain the node `v`. -/
def incidence (E : Finset Tri) (v : Node) : ℕ := (E.filter (fun t => v ∈ verts t)).card

/-- The syndrome of the error-set `E`: the nodes lying in an odd number of errors of `E`. -/
def syndrome (E : Finset Tri) : Finset Node :=
  (E.biUnion verts).filter (fun v => incidence E v % 2 = 1)

/-- `S` is a syndrome (of the infinite lattice): some finite error-set generates it. -/
def IsSyndrome (S : Finset Node) : Prop := ∃ E : Finset Tri, syndrome E = S

/-- `E` is a minimum weight decoding of `S`: it generates `S` and no error-set generating `S`
is smaller. -/
def IsMinWeight (E : Finset Tri) (S : Finset Node) : Prop :=
  syndrome E = S ∧ ∀ E' : Finset Tri, syndrome E' = S → E.card ≤ E'.card

/-- `E` generates `S` and `|E| ≤ (1 + ε) OPT(S)`, i.e. `|E| ≤ (1 + ε)|E₀|` for every error-set
`E₀` generating `S`. -/
def IsApproxDecoding (ε : ℝ) (S : Finset Node) (E : Finset Tri) : Prop :=
  syndrome E = S ∧ ∀ E₀ : Finset Tri, syndrome E₀ = S → (E.card : ℝ) ≤ (1 + ε) * E₀.card

/-- Graph distance in the triangular lattice: `max(|Δu|, |Δv|, |Δu + Δv|)`. -/
def latDist (p q : Node) : ℕ :=
  max (p.1 - q.1).natAbs (max (p.2 - q.2).natAbs (p.1 - q.1 + (p.2 - q.2)).natAbs)

/-- The diameter of a finite set of nodes: the largest lattice distance between two of them. -/
def diameter (S : Finset Node) : ℕ := S.sup fun p => S.sup fun q => latDist p q

/-- The colour of a node, `(u + 2v) mod 3`. -/
def colour (p : Node) : ZMod 3 := ((p.1 + 2 * p.2 : ℤ) : ZMod 3)

/-- The six linear forms whose level lines are monochromatic rows of nodes (Figure 5): `u + 2v`,
`u - v`, `2u + v` and their negatives. A half plane `{p : c ≤ rowForm r p}` has first row
`rowForm r p = c`, second row `c + 1`, third row `c + 2`; every face meets three consecutive rows,
one node in each. -/
def rowForm (r : Fin 6) (p : Node) : ℤ :=
  match r with
  | 0 => p.1 + 2 * p.2
  | 1 => -(p.1 + 2 * p.2)
  | 2 => p.1 - p.2
  | 3 => -(p.1 - p.2)
  | 4 => 2 * p.1 + p.2
  | 5 => -(2 * p.1 + p.2)

/-! ### The bounded (triangular) colour code and the reduced colour code (Section 6) -/

/-- The checks of the order-`k` triangular colour code (distance `2k + 1`). -/
def checks (k : ℕ) : Finset Node := (colorChecks k).toFinset

/-- The qubits (faces contained in `T`, p. 11) of the order-`k` triangular colour code. -/
def qubits (k : ℕ) : Finset Tri := (colorQubits k).toFinset

/-- The syndrome of `E` in the bounded colour code: its defects that are checks of the code. -/
def boundedSyndrome (k : ℕ) (E : Finset Tri) : Finset Node :=
  (syndrome E).filter (fun v => v ∈ checks k)

/-- The nodes removed in the reduced colour code (p. 11): nodes of qubits of `T` that are not
checks of `T`. -/
def removedNodes (k : ℕ) : Finset Node :=
  ((qubits k).biUnion verts).filter (fun v => v ∉ checks k)

/-- The syndrome of `E` in the reduced colour code: its defects other than the removed nodes. -/
def reducedSyndrome (k : ℕ) (E : Finset Tri) : Finset Node :=
  (syndrome E).filter (fun v => v ∉ removedNodes k)

/-- The indicator vector over `𝔽₂` of an error-set. -/
def indicator (E : Finset Tri) : Tri → ZMod 2 := fun t => if t ∈ E then 1 else 0

/-- The X-stabilizer generator (star) of the check `v` of the order-`k` code: the qubits of the
code containing `v`. -/
def star (k : ℕ) (v : Node) : Tri → ZMod 2 :=
  fun t => if t ∈ qubits k ∧ v ∈ verts t then 1 else 0

/-- The X-stabilizers of the order-`k` code: the `𝔽₂`-span of the stars of its checks. -/
def xStabilizers (k : ℕ) : Submodule (ZMod 2) (Tri → ZMod 2) :=
  Submodule.span (ZMod 2) ((star k) '' (↑(checks k) : Set Node))

end ColourApproxDecode

end


