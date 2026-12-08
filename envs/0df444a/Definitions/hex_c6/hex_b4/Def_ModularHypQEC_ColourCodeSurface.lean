-- Prove2me | Definitions.hex_c6.hex_b4.Def_ModularHypQEC_ColourCodeSurface
-- name    : ModularHypQEC_ColourCodeSurface
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:35.696481+00:00
-- url     : https://prove2.me/theorems/c6b4f757-6c4f-53b4-8e22-a067c21d2188
-- title:
--   Colour codes on closed surfaces: X distance (S59), restricted lattices $R_C$, $\mathrm{Res}_C$ (S60), $d_{\mathrm{res}}$ and $d_{\mathrm{string}}$ (S55)
-- statement:
--   The colour code tiling $T$ (trivalent, three-face-colourable, on a closed surface $\Sigma$) is given by its dual triangulation $T^\triangle$: vertices $V$ coloured $R,G,B$ (the faces of $T$), edges $E$, and triangles $F$ (the vertices of $T$, i.e. the data qubits). Each triangle $f$ has one vertex of each colour and, opposite its vertex of colour $c$, an edge of colour $c$; the colour of an edge is the complement of the colours of its endpoints (equivalently the colour of the edge of $T$ it crosses).
--
--   **Setting of Section S10 B.** $T^\triangle$ triangulates a closed surface (every edge lies in exactly two triangles, and the triangles around each vertex are connected through the edges at that vertex), $T$ is connected (any two triangles are joined by a chain of triangles sharing edges), $\Sigma$ is orientable (the triangles can be signed so that adjacent triangles have opposite signs), and $\Sigma$ has genus $g\ge1$, i.e. $H_1(T^\triangle;\mathbb F_2)\neq0$.
--
--   **Colour code and X distance.** A qubit on every triangle, an X and a Z generator on every vertex $v$, supported on the triangles around $v$. $H$ is the Z parity-check matrix, $(Hx)_v=\sum_{f\ni v}x_f$. An X error $x$ with $Hx=0$ has non-trivial logical action ($Lx\neq0$ for the Z logical matrix $L$) iff $x$ is not a sum of X stabilizers. The X distance is (S59) $d=\min\{|x|:x\in\mathbb F_2^n\setminus\{0\},\ Hx=0,\ Lx\neq0\}$.
--
--   **Restricted lattices (S60).** $R_C$ has as vertices the vertices of $T^\triangle$ of the two colours $\neq C$, as edges the $C$-coloured edges of $T^\triangle$, and one face for every $C$-coloured vertex $w$, bounded by the $C$-coloured edges of the triangles around $w$. For a qubit $v$, $e_C(v)$ is the $C$-coloured edge of its triangle $\tau_v$, and $\mathrm{Res}_C(x)=\sum_vx_ve_C(v)\in C_1(R_C;\mathbb F_2)$. $s^{\mathrm{res}}_C$ is the systole of $R_C$, and $d_{\mathrm{res}}=\mathrm{median}(s^{\mathrm{res}}_R,s^{\mathrm{res}}_G,s^{\mathrm{res}}_B)$. A chain of $R_C$ is also a chain of $T^\triangle$.
--
--   **Stringlike distance (S53)-(S55).** For a 1-cycle $\alpha$ of $T$ (whose vertices are the triangles, edges the edges and faces the vertices of $T^\triangle$) and a colour $C$, $\alpha_C$ is the set of its colour-$C$ edges and $|X^\alpha_C|=|V(\alpha_C)|=2|\alpha_C|$. $d_{\mathrm{string}}$ is the minimum of $2|\alpha_C|$ over all homologically non-trivial cycles $\alpha$ of $T$ and all colours $C$.
--
--   **Formalization Note** "$Lx\neq0$" is encoded as "$x$ is not in the span of the X-check rows"; for $Hx=0$ the two agree for every choice of Z logical matrix, because the Z stabilizers and Z logicals together span the Z operators commuting with all X stabilizers. Distances and systoles are in $\mathbb N\cup\{\infty\}$.
-- source:
--   Higgott, Sayginel, Heras, He, Jochym-O'Connor, Senior, Zhang, Edlich, Spencer, McEwen, Gidney, Bausch, Kohli, Neven, Low-Overhead Quantum Error Correction with Boundary-Connected Planar Modules, arXiv:2610.03682v1, Section S5 A, SI pp. 35-36 (PDF 54-55); Section S10 A-B, SI pp. 76-79 (PDF 95-98)

import Mathlib
import Definitions.hex_a4.hex_56.Def_ModularHypQEC_Homology

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ModularHypQEC

/-!
# Colour codes on closed surfaces, the X distance (S59), restricted lattices, `Res_C`, `d_res`
# and `d_string`

Higgott et al., arXiv:2610.03682v1, Section S2 A (SI p. 12 = PDF 31), Section S5 A
(SI pp. 35-36 = PDF 54-55), Section S9 (SI p. 66 = PDF 85) and Section S10 A-B
(SI pp. 76-79 = PDF 95-98).

The colour code tiling `T` (trivalent, three-face-colourable, on a closed surface `Σ`) is
encoded by its dual triangulation `T△`: vertices `V` (= faces of `T`, coloured `R, G, B` =
`0, 1, 2`), edges `E` (= edges of `T`, crossing them) and triangles `F` (= vertices of `T` =
data qubits). Every triangle `f` has one vertex `fv f c` of each colour `c` and one edge `fe f c`
of each colour `c`: the edge opposite `fv f c`, whose colour is the complement of its endpoints'
colours. `ev e c` is the endpoint of colour `c` of `e` (for `c ≠ ecol e`).

The colour code has a qubit on each triangle and an X and a Z generator on each vertex `v`,
supported on the triangles around `v`. `H` is its Z parity-check matrix, and the X distance
(S59) is `min{|x| : x ≠ 0, Hx = 0, Lx ≠ 0}`.
-/

/-- A three-vertex-coloured triangulation (the dual `T△` of a colour code tiling `T`). -/
structure ColourTriangulation where
  /-- vertices of `T△` (faces of `T`) -/
  V : Type
  /-- edges of `T△` -/
  E : Type
  /-- triangles of `T△` (vertices of `T`, the data qubits) -/
  F : Type
  [fV : Fintype V]
  [fE : Fintype E]
  [fF : Fintype F]
  [dV : DecidableEq V]
  [dE : DecidableEq E]
  [dF : DecidableEq F]
  /-- vertex colour -/
  vcol : V → Fin 3
  /-- edge colour -/
  ecol : E → Fin 3
  /-- `fv f c`: the vertex of colour `c` of the triangle `f` -/
  fv : F → Fin 3 → V
  /-- `fe f c`: the edge of colour `c` of the triangle `f` (opposite `fv f c`) -/
  fe : F → Fin 3 → E
  /-- `ev e c`: the endpoint of colour `c` of the edge `e` (`c ≠ ecol e`) -/
  ev : E → Fin 3 → V

attribute [instance] ColourTriangulation.fV ColourTriangulation.fE ColourTriangulation.fF
  ColourTriangulation.dV ColourTriangulation.dE ColourTriangulation.dF

namespace ColourTriangulation

variable (T : ColourTriangulation)

/-- Two triangles are adjacent when they share an edge. -/
def Adjacent (f f' : T.F) : Prop := f ≠ f' ∧ ∃ c, T.fe f c = T.fe f' c

/-- `T△` is a three-coloured triangulation of a closed surface: colours and incidences are
consistent, every edge lies in exactly two triangles, and the triangles around every vertex
are connected through edges at that vertex (the star of every vertex is a disc). -/
def IsClosedSurface : Prop :=
  (∀ f c, T.vcol (T.fv f c) = c) ∧
  (∀ f c, T.ecol (T.fe f c) = c) ∧
  (∀ f c c', c' ≠ c → T.ev (T.fe f c) c' = T.fv f c') ∧
  (∀ e, (Finset.univ.filter fun f => T.fe f (T.ecol e) = e).card = 2) ∧
  (∀ v f f', T.fv f (T.vcol v) = v → T.fv f' (T.vcol v) = v →
    Relation.ReflTransGen
      (fun g g' => T.fv g (T.vcol v) = v ∧ ∃ c, c ≠ T.vcol v ∧ g ≠ g' ∧ T.fe g c = T.fe g' c)
      f f')

/-- The tiling is connected: any two triangles are joined by a chain of adjacent triangles. -/
def Connected : Prop := ∀ f f' : T.F, Relation.ReflTransGen T.Adjacent f f'

/-- The surface is orientable: the triangles can be signed so that adjacent triangles get
opposite signs (equivalently, the colour order `R → G → B` around a triangle defines a global
orientation after flipping the triangles of one sign). -/
def Orientable : Prop := ∃ σ : T.F → ZMod 2, ∀ f f', T.Adjacent f f' → σ f ≠ σ f'

/-- The triangulation `T△` as a 2-complex over `𝔽₂`. -/
def complex : F2Complex where
  V := T.V
  E := T.E
  F := T.F
  d1 e v := ∑ c : Fin 3, if c ≠ T.ecol e ∧ T.ev e c = v then 1 else 0
  d2 f e := ∑ c : Fin 3, if T.fe f c = e then 1 else 0

/-- The colour code tiling `T = (T△)*` as a 2-complex: vertices = triangles of `T△`,
edges = edges of `T△` (dual), faces = vertices of `T△`. -/
def dualComplex : F2Complex where
  V := T.F
  E := T.E
  F := T.V
  d1 e f := ∑ c : Fin 3, if T.fe f c = e then 1 else 0
  d2 v e := ∑ c : Fin 3, if c ≠ T.ecol e ∧ T.ev e c = v then 1 else 0

/-- The surface has positive genus: `H₁(Σ; 𝔽₂) ≠ 0`. -/
def PositiveGenus : Prop := T.complex.HasNontrivialHomology

/-- The support of the stabilizer generators on the vertex `v`: the triangles around `v`. -/
def star (v : T.V) : Finset T.F := Finset.univ.filter fun f => T.fv f (T.vcol v) = v

/-- The Z parity-check matrix `H` applied to an X error `x ∈ 𝔽₂ⁿ`: the syndrome
`(Hx)_v = Σ_{f ∋ v} x_f`. -/
def Hmul (x : T.F → ZMod 2) : T.V → ZMod 2 := fun v => ∑ f ∈ T.star v, x f

/-- The rows of `H` (equal to the X-check rows: colour codes are self-dual). -/
def checkRow (v : T.V) : T.F → ZMod 2 := fun f => if f ∈ T.star v then 1 else 0

/-- The span of the X stabilizers (the row space of `H`). -/
def stabSpan : Submodule (ZMod 2) (T.F → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range T.checkRow)

/-- An X error has non-trivial logical action, `Lx ≠ 0`, for an X error with `Hx = 0`: it is
not a product of X stabilizers (the rows of a Z logical matrix `L` complete the Z stabilizers
to all Z operators commuting with the X stabilizers). -/
def NontrivialLogical (x : T.F → ZMod 2) : Prop := x ∉ T.stabSpan

/-- Hamming weight `|x|`. -/
def hw (x : T.F → ZMod 2) : ℕ := (Finset.univ.filter fun f => x f ≠ 0).card

/-- The X distance (S59): `d = min{|x| : x ∈ 𝔽₂ⁿ ∖ {0}, Hx = 0, Lx ≠ 0}`. -/
def xDistance : ℕ∞ :=
  ⨅ (x : T.F → ZMod 2) (_ : x ≠ 0) (_ : T.Hmul x = 0) (_ : T.NontrivialLogical x), (T.hw x : ℕ∞)

/-- The `C`-restricted lattice `R_C`: vertices of `T△` of the two colours `≠ C`, edges the
`C`-coloured edges of `T△`, and one face for every deleted `C`-coloured vertex, bounded by the
`C`-coloured edges of the triangles around it. -/
def restricted (C : Fin 3) : F2Complex where
  V := {v : T.V // T.vcol v ≠ C}
  E := {e : T.E // T.ecol e = C}
  F := {v : T.V // T.vcol v = C}
  d1 e v := T.complex.d1 e.1 v.1
  d2 w e := ∑ f : T.F, if T.fv f C = w.1 ∧ T.fe f C = e.1 then 1 else 0

/-- The `C`-restriction (S60): `Res_C(x) = Σ_v x_v e_C(v) ∈ C₁(R_C; 𝔽₂)`, where `e_C(v)` is the
`C`-coloured edge of the triangle `τ_v`. -/
def res (C : Fin 3) (x : T.F → ZMod 2) : (T.restricted C).E → ZMod 2 :=
  fun e => ∑ f : T.F, if T.fe f C = e.1 then x f else 0

/-- A chain of `R_C` viewed as a chain of `T△` (the edges of `R_C` are edges of `T△`). -/
def incl (C : Fin 3) (c : (T.restricted C).E → ZMod 2) : T.E → ZMod 2 :=
  fun e => if h : T.ecol e = C then c ⟨e, h⟩ else 0

/-- The systole `s^res_C` of the restricted lattice `R_C`. -/
def sres (C : Fin 3) : ℕ∞ := (T.restricted C).systole

/-- `d_res := median(s^res_R, s^res_G, s^res_B)` (S63). -/
def dres : ℕ∞ := median3 (T.sres 0) (T.sres 1) (T.sres 2)

/-- `|α_C|`: the number of colour-`C` edges of a 1-chain `α` of `T`. -/
def colourEdges (α : T.E → ZMod 2) (C : Fin 3) : ℕ :=
  (Finset.univ.filter fun e => α e ≠ 0 ∧ T.ecol e = C).card

/-- The stringlike distance (S53)-(S55): the minimum of `w_string(α) = min_C 2|α_C|`
(`= |X^α_C|`) over the homologically non-trivial cycles `α` of `T`. -/
def dstring : ℕ∞ :=
  ⨅ (α : T.E → ZMod 2) (_ : T.dualComplex.IsCycle α) (_ : ¬ T.dualComplex.IsBoundary α)
    (C : Fin 3), ((2 * T.colourEdges α C : ℕ) : ℕ∞)

/-- The setting of Section S10 B: a finite, connected, three-coloured triangulation of a closed
orientable surface `Σ_g` of genus `g ≥ 1`. -/
def IsColourCodeSurface : Prop :=
  T.IsClosedSurface ∧ T.Connected ∧ T.Orientable ∧ T.PositiveGenus

end ColourTriangulation

end ModularHypQEC


