-- Prove2me | Definitions.hex_31.hex_3a.Def_FTQLPhases_ColorCode
-- name    : FTQLPhases_ColorCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:41.455456+00:00
-- url     : https://prove2.me/theorems/313adf59-3709-5411-b599-b1b89d186742
-- title:
--   Color-code lattices tiling a $D$-simplex and the $(x,z)$ color codes $\Sigma^{(x,z)}_{\Gamma_D}$, $\Sigma^{(x',z')}_{\Gamma_{D-1}}$
-- statement:
--   A color-code lattice $\Gamma_D$ tiling a $D$-simplex with linear dimension $L$ is described by its dual: a geometric triangulation $\mathcal L$ of $L\cdot\Delta^D$ whose vertices are $(D+1)$-coloured so that every $D$-simplex carries all colours, the $D+1$ corners carry distinct colours and the boundary is not subdivided. Qubits (vertices of $\Gamma_D$) are the $D$-simplices of $\mathcal L$, adjacent when they share a $(D-1)$-face. The $(x,z)$ color code places X-type generators on the qubits containing an interior $x$-simplex and Z-type generators on those containing an interior $z$-simplex (X on $(D-x)$-cells, Z on $(D-z)$-cells of $\Gamma_D$); it is a stabilizer code for $x+z=D-2$. The facet $\Gamma_{D-1}$ opposite the colour-$c$ corner consists of the qubits containing that corner; its $(x',z')$ code has generators on the interior simplices of the corner's link, and it is padded with $|0\rangle$ on $\Gamma_D\setminus\Gamma_{D-1}$.
--
--   **Formalization Note** The paper fixes the lattice class by reference to [80, 81, 96-98]; this is the standard dual description, used as a reading. The padding follows the convention for qubits not in the system (the proof of Theorem 2 pads with a fixed state $\rho_Q$).
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Section V C, p. 15, Fig. 6

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer
import Definitions.hex_c2.hex_cb.Def_FTQLPhases_SingleShot

/-!
# Color codes on lattices tiling a D-simplex

Coane, Gu, Kubica, arXiv:2609.39879v1, Section V C (p. 15), Fig. 6, refs. [80, 81, 96-98].

**Formalization Note (reading).** The paper fixes the lattice class only by reference. We use the
standard dual description of a color-code lattice `Γ_D` tiling a `D`-simplex: a geometric
triangulation `ℒ` of the simplex `L·Δ^D` (corners `0` and `L e_i`) whose vertices are
`(D+1)`-coloured so that every `D`-simplex carries all colours, whose `D + 1` corners carry
distinct colours, and whose boundary is not subdivided (every non-corner vertex is interior).
Qubits (the vertices of `Γ_D`) are the `D`-simplices of `ℒ`; a `k`-cell of `Γ_D` is dual to an
interior `(D−k)`-simplex `δ` of `ℒ`, with vertex set the `D`-simplices containing `δ`. Thus the
`(x, z)` color code has X-type generators on interior `x`-simplices and Z-type generators on interior
`z`-simplices (X on `(D−x)`-cells, Z on `(D−z)`-cells); it is a stabilizer code for
`x + z = D − 2`. Two qubits are adjacent when the `D`-simplices share a `(D−1)`-face.
The `(D−1)`-dimensional facet `Γ_{D−1}` opposite the colour-`c` corner consists of the qubits
containing that corner (the star of the corner; its link triangulates a `(D−1)`-simplex with the
remaining colours), and its `(x', z')` color code has generators on the interior simplices of the
link. On the qubits of `Γ_D ∖ Γ_{D−1}` the facet code is padded with `|0⟩` (single-qubit `Z`
generators), following the global convention for qudits not in the system.
-/

open Matrix

namespace FTQLPhases

/-- A coloured, embedded simplicial complex `ℒ` (dual description of a color-code lattice). -/
structure SimplexColorLattice (D : ℕ) where
  /-- vertices of `ℒ` -/
  W : Type
  [fW : Fintype W]
  [dW : DecidableEq W]
  /-- simplices of `ℒ` (as vertex sets) -/
  simp : Finset (Finset W)
  /-- vertex colouring -/
  col : W → Fin (D + 1)
  /-- the corners of the big simplex -/
  corner : Fin (D + 1) → W
  /-- embedding into `ℝ^D` -/
  pos : W → EuclideanSpace ℝ (Fin D)
  /-- linear dimension -/
  L : ℕ

attribute [instance] SimplexColorLattice.fW SimplexColorLattice.dW

namespace SimplexColorLattice

variable {D : ℕ} (T : SimplexColorLattice D)

/-- Corner `c` of the simplex `L·Δ^D`: `L e_c` for `c < D`, the origin for `c = D`. -/
noncomputable def cornerPos (c : Fin (D + 1)) : EuclideanSpace ℝ (Fin D) :=
  if h : (c : ℕ) < D then (T.L : ℝ) • EuclideanSpace.single ⟨c, h⟩ (1 : ℝ) else 0

/-- The big simplex `L·Δ^D`. -/
def bigSimplex : Set (EuclideanSpace ℝ (Fin D)) := convexHull ℝ (Set.range T.cornerPos)

/-- The geometric simplex of `s`. -/
def geom (s : Finset T.W) : Set (EuclideanSpace ℝ (Fin D)) := convexHull ℝ (T.pos '' (s : Set T.W))

/-- `ℒ` is a `(D+1)`-coloured triangulation of `L·Δ^D` with unsubdivided boundary. -/
def IsValid : Prop :=
  -- an abstract simplicial complex of pure dimension `D`
  (∀ s ∈ T.simp, ∀ t : Finset T.W, t ⊆ s → t.Nonempty → t ∈ T.simp) ∧
  (∀ w : T.W, ({w} : Finset T.W) ∈ T.simp) ∧
  (∀ s ∈ T.simp, s.card ≤ D + 1 ∧ ∃ t ∈ T.simp, s ⊆ t ∧ t.card = D + 1) ∧
  -- geometric triangulation of `L·Δ^D`
  (∀ s ∈ T.simp, AffineIndependent ℝ (fun w : (s : Set T.W) => T.pos w)) ∧
  (∀ s ∈ T.simp, ∀ t ∈ T.simp, T.geom s ∩ T.geom t = T.geom (s ∩ t)) ∧
  (⋃ s ∈ T.simp, T.geom s) = T.bigSimplex ∧
  -- colouring
  (∀ s ∈ T.simp, ∀ u ∈ s, ∀ v ∈ s, T.col u = T.col v → u = v) ∧
  (∀ c, T.col (T.corner c) = c ∧ T.pos (T.corner c) = T.cornerPos c) ∧
  -- unsubdivided boundary
  (∀ w : T.W, w ∉ Set.range T.corner → T.pos w ∈ interior T.bigSimplex)

/-- Qubits: the `D`-simplices of `ℒ`. -/
def Qb : Type := {s : Finset T.W // s ∈ T.simp ∧ s.card = D + 1}

noncomputable instance : Fintype T.Qb := by unfold Qb; classical infer_instance

instance : DecidableEq T.Qb := by unfold Qb; infer_instance

/-- The qubit graph: two `D`-simplices sharing a `(D−1)`-face. -/
def qubitGraph : SimpleGraph T.Qb :=
  SimpleGraph.fromRel fun s t => (s.1 ∩ t.1).card = D

/-- The corner set. -/
def corners : Finset T.W := Finset.univ.image T.corner

/-- Interior `j`-simplices of `ℒ` (not contained in the unsubdivided boundary). -/
def interiorSimp (j : ℕ) : Finset (Finset T.W) :=
  T.simp.filter (fun δ => δ.card = j + 1 ∧ ¬ δ ⊆ T.corners)

/-- Interior `j`-simplices of the link of corner `c`. -/
def linkSimp (c : Fin (D + 1)) (j : ℕ) : Finset (Finset T.W) :=
  T.simp.filter (fun δ => δ.card = j + 1 ∧ T.corner c ∉ δ ∧ insert (T.corner c) δ ∈ T.simp ∧
    ¬ δ ⊆ T.corners)

/-- Indicator vector of the qubits containing `δ`. -/
noncomputable def starVec (δ : Finset T.W) : T.Qb → ZMod 2 := by
  classical exact fun s => if δ ⊆ s.1 then 1 else 0

/-- The `(x, z)` color code on `Γ_D` (qubits `d = 2`). -/
noncomputable def colorCode (x z : ℕ) : StabCode T.Qb 2 :=
  cssCode (fun i => T.starVec ((T.interiorSimp x).equivFin.symm i).1)
    (fun j => T.starVec ((T.interiorSimp z).equivFin.symm j).1)

/-- The `(x', z')` color code on the facet `Γ_{D−1}` opposite corner `c` (the star of the corner),
padded with `|0⟩` on the remaining qubits. -/
noncomputable def facetCode (c : Fin (D + 1)) (x' z' : ℕ) : StabCode T.Qb 2 := by
  classical exact (
    cssCode (fun i => T.starVec (insert (T.corner c) ((T.linkSimp c x').equivFin.symm i).1))
      (Fin.append
        (fun j => T.starVec (insert (T.corner c) ((T.linkSimp c z').equivFin.symm j).1))
        (fun q : Fin (Finset.univ.filter (fun s : T.Qb => T.corner c ∉ s.1)).card =>
          fun s => if s = ((Finset.univ.filter (fun s : T.Qb => T.corner c ∉ s.1)).equivFin.symm q).1
            then 1 else 0)))

end SimplexColorLattice

end FTQLPhases


