-- Prove2me | Definitions.hex_69.hex_98.Def_CoupledLayerCodes_XCube
-- name    : CoupledLayerCodes_XCube
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:23.198779+00:00
-- url     : https://prove2.me/theorems/69984dfa-ec6a-523a-8c27-4bd08d482741
-- title:
--   The X-cube model on the periodic cubic lattice and its coupled-layer data
-- statement:
--   On the periodic $L_x\times L_y\times L_z$ lattice: the classical code of Eq. (3) (p. 6), Ising chains along every x- and y-line of the square lattice, $E\xrightarrow{d_1^T}V\oplus V$ with $b_{v,x}=ZZ$ on the two x-edges at $v$ and $b_{v,y}=ZZ$ on the two y-edges; the mapping cone (4) (p. 7) with plaquette excitations $e_{x,p}$ ($X$ on the four edges of $p$), $\epsilon'_x=\partial^x\otimes\partial^y$ (four corners) and $d'^T=(\mathbb 1\ \mathbb 1)^T$; the X-basis repetition code $\delta_2=\partial^z$ along $z$ (p. 10); and the resulting CSS coupled-layer data. The **X-cube model** on the edges of the cubic lattice has the cube terms ($X$ on the twelve edges of a cube) and three vertex terms per vertex ($Z$ on the four edges at the vertex in the xy-, xz- and yz-planes). The coupled-layer qubits $(E\otimes V^z)\oplus(V\otimes E^z)$ are identified with the edges "in the x − y plane and the z-direction" (p. 10).
--
--   **Formalization Note** `XCube.isingCSS`, `cone4`, `repX`, `noZCone`, `data`, `cubeTerm`, `vertexTerm`, `xcubeGroup`, `edgeMap`; the X-cube model is defined independently of the coupled-layer construction.
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Sec. II C 1 pp. 6-8, Sec. III C pp. 10-11, Appendix A.1 p. 31

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

/-!
The X-cube model on the periodic cubic lattice and the data of its CSS coupled-layer construction
(Sec. II C 1, Eqs. (3)–(4), and Sec. III C): the stacked Ising chains of Eq. (3), the mapping cone
(4) and the X-basis repetition code
(Zhang, Wei, Tantivasadakarn, *Coupled-Layer Codes: Beyond Quantum Product Constructions*,
arXiv:2608.10069v1, pp. 6–11, 31).
The lattice is the periodic `L_x × L_y × L_z` lattice (the boundary condition of Appendix A.1).
-/

noncomputable section

namespace CoupledLayerCodes

namespace XCube

variable (Lx Ly Lz : ℕ)

/-- Vertices of the periodic 2D square lattice; also used to label plaquettes (the plaquette with
lower-left corner `v`) and the x- and y-edges starting at `v`. -/
abbrev V2 : Type := ZMod Lx × ZMod Ly

/-- Edges of the square lattice: `inl v` is the x-edge from `v` to `v + (1,0)`, `inr v` the y-edge
from `v` to `v + (0,1)` (`E = (Eˣ ⊗ Vʸ) ⊕ (Vˣ ⊗ Eʸ)`, p. 6). -/
abbrev E2 : Type := V2 Lx Ly ⊕ V2 Lx Ly

/-- The unit steps. -/
def ex : V2 Lx Ly := (1, 0)
/-- The unit steps. -/
def ey : V2 Lx Ly := (0, 1)

/-- The classical code of Eq. (3) (p. 6): Ising chains along every x- and y-line of the square
lattice, `E --d₁ᵀ--> V ⊕ V`, with Z-checks `b_{v,x} = Z Z` on the two x-edges at `v` and
`b_{v,y} = Z Z` on the two y-edges at `v`; there are no X-checks (`A₁ = ∅`). -/
def isingCSS : CSSCode Empty (E2 Lx Ly) (V2 Lx Ly ⊕ V2 Lx Ly) where
  δ a := a.elim
  d
    | .inl v => Finsupp.single (Sum.inl v) 1 + Finsupp.single (Sum.inl (v - ex Lx Ly)) 1
    | .inr v => Finsupp.single (Sum.inr v) 1 + Finsupp.single (Sum.inr (v - ey Lx Ly)) 1
  δT _ := 0
  dT
    | .inl v => Finsupp.single (Sum.inl v) 1 + Finsupp.single (Sum.inl (v + ex Lx Ly)) 1
    | .inr v => Finsupp.single (Sum.inr v) 1 + Finsupp.single (Sum.inr (v + ey Lx Ly)) 1

/-- The mapping cone (4) (p. 7): excitations are the plaquettes `P`, with
`ε_x = (𝟙 ⊗ ∂ʸ, ∂ˣ ⊗ 𝟙)ᵀ` (the four edges of the plaquette, `e_{x,p}` = X on them),
`ε'_x = ∂ˣ ⊗ ∂ʸ` (the four corners), and `d'ᵀ = (𝟙 𝟙)ᵀ`, i.e. `Γ_x(b_{v,x}) = Γ_x(b_{v,y}) = Z_v`. -/
def cone4 : XCone (E2 Lx Ly) (V2 Lx Ly ⊕ V2 Lx Ly) (V2 Lx Ly) (V2 Lx Ly) where
  ε p := Finsupp.single (Sum.inl p) 1 + Finsupp.single (Sum.inl (p + ey Lx Ly)) 1 +
    Finsupp.single (Sum.inr p) 1 + Finsupp.single (Sum.inr (p + ex Lx Ly)) 1
  ε' p := Finsupp.single p 1 + Finsupp.single (p + ex Lx Ly) 1 + Finsupp.single (p + ey Lx Ly) 1 +
    Finsupp.single (p + ex Lx Ly + ey Lx Ly) 1
  d'
    | .inl v => Finsupp.single v 1
    | .inr v => Finsupp.single v 1

/-- The repetition code in the X basis on the periodic 1D lattice of length `L_z` (p. 10):
`δ₂ = ∂ᶻ : Eᶻ → Vᶻ`, the edge `k` (from `k` to `k+1`) is the X-check `X_k X_{k+1}`; `B₂ = ∅`. -/
def repX : CSSCode (ZMod Lz) (ZMod Lz) Empty where
  δ k := Finsupp.single k 1 + Finsupp.single (k + 1) 1
  d b := b.elim
  δT q := Finsupp.single q 1 + Finsupp.single (q - 1) 1
  dT _ := 0

/-- The trivial Z-type cone (no Z-excitations are condensed). -/
def noZCone : ZCone Empty (E2 Lx Ly) Empty Empty where
  ε e := e.elim
  ε' e := e.elim
  δ' a := a.elim

/-- The CSS coupled-layer data of the X-cube construction (Sec. III C, pp. 10–11). -/
def data : CSSCLData Empty (E2 Lx Ly) (V2 Lx Ly ⊕ V2 Lx Ly) (ZMod Lz) (ZMod Lz) Empty
    (V2 Lx Ly) (V2 Lx Ly) Empty Empty where
  C1 := isingCSS Lx Ly
  C2 := repX Lz
  KX := cone4 Lx Ly
  KZ := noZCone Lx Ly

/-- Vertices of the periodic cubic lattice. -/
abbrev V3 : Type := ZMod Lx × ZMod Ly × ZMod Lz

/-- Edges of the cubic lattice: `(v, i)` is the edge from `v` to `v + e_i` (`i = 0, 1, 2` for
the x-, y-, z-directions). -/
abbrev Edge3 : Type := V3 Lx Ly Lz × Fin 3

/-- The unit step in direction `i`. -/
def step (i : Fin 3) : V3 Lx Ly Lz :=
  if i = 0 then (1, 0, 0) else if i = 1 then (0, 1, 0) else (0, 0, 1)

/-- The X-cube cube term at the cube with lowest corner `v`: `X` on its twelve edges. -/
def cubeTerm (v : V3 Lx Ly Lz) : Pauli (Edge3 Lx Ly Lz) :=
  ∑ a : Fin 2, ∑ b : Fin 2,
    (pauliAt .X (v + (a : ℕ) • step Lx Ly Lz 1 + (b : ℕ) • step Lx Ly Lz 2, (0 : Fin 3)) +
     pauliAt .X (v + (a : ℕ) • step Lx Ly Lz 0 + (b : ℕ) • step Lx Ly Lz 2, (1 : Fin 3)) +
     pauliAt .X (v + (a : ℕ) • step Lx Ly Lz 0 + (b : ℕ) • step Lx Ly Lz 1, (2 : Fin 3)))

/-- The X-cube vertex term at `v` in the plane spanned by the directions `i ≠ j`: `Z` on the four
edges at `v` in the directions `±e_i`, `±e_j`. -/
def vertexTerm (v : V3 Lx Ly Lz) (i j : Fin 3) : Pauli (Edge3 Lx Ly Lz) :=
  pauliAt .Z (v, i) + pauliAt .Z (v - step Lx Ly Lz i, i) +
    pauliAt .Z (v, j) + pauliAt .Z (v - step Lx Ly Lz j, j)

/-- The stabilizer group of the X-cube model: the cube terms and the three vertex terms (xy, xz and
yz planes) at every vertex. -/
def xcubeGroup : Submodule (ZMod 2) (Pauli (Edge3 Lx Ly Lz)) :=
  Submodule.span (ZMod 2)
    (Set.range (cubeTerm Lx Ly Lz) ∪ Set.range (fun v => vertexTerm Lx Ly Lz v 0 1) ∪
      Set.range (fun v => vertexTerm Lx Ly Lz v 0 2) ∪
      Set.range (fun v => vertexTerm Lx Ly Lz v 1 2))

/-- The identification of the qubits `(E ⊗ Vᶻ) ⊕ (V ⊗ Eᶻ)` of the coupled-layer code with the edges
of the cubic lattice "in the x − y plane and the z-direction, respectively" (p. 10). -/
def edgeMap : (data Lx Ly Lz).Qubit → Edge3 Lx Ly Lz
  | .inl (.inl v, k) => ((v.1, v.2, k), 0)
  | .inl (.inr v, k) => ((v.1, v.2, k), 1)
  | .inr (.inl (v, k)) => ((v.1, v.2, k), 2)
  | .inr (.inr (x, _)) => x.elim

end XCube

end CoupledLayerCodes

end


