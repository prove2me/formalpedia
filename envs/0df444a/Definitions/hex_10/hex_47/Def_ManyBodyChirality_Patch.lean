-- Prove2me | Definitions.hex_10.hex_47.Def_ManyBodyChirality_Patch
-- name    : ManyBodyChirality_Patch
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:02.615586+00:00
-- url     : https://prove2.me/theorems/10477cdb-443b-59be-8366-cafe94acc64a
-- title:
--   Patch states, the Fig. 6 four-partition, the Fig. 11 Y-partition and $n$-partite chirality (Definitions 3, 9)
-- statement:
--   For a finite region $X$ of the lattice, $\rho_X$ is the stabilizer mixed state of the plaquette stabilizers fully supported in $X$ (p. 35), i.e. the reduced state $\mathrm{Tr}_{X^c}\rho$.
--
--   **Definition 9.** A state $\rho$ on $A_1\cdots A_n$ is **$n$-partite chiral** if there is no channel $Q=\bigotimes_jQ_{A_j}$ (each $Q_{A_j}$ an arbitrary channel on $A_j$) with $Q(\rho)=\rho^*$.
--
--   **Fig. 6 partition at scale $n$.** In planar coordinates $(x_1,x_2)$ relative to a face (multiples of $a_1,a_2$), $ABCD$ is the hexagon $|x_1|,|x_2|,|x_1+x_2|<3n+1$ and $E$ is the rest; $D$ is the central triangle $x_1>-n$, $x_2>-n$, $x_1+x_2<n$; the rays continuing its three sides cut the rest into $A=\{x_1<-n,\ x_2>-n\}$, $B=\{x_1>-n,\ x_1+x_2>n\}$, $C=\{x_2<-n,\ x_1+x_2<n\}$. Every pair of parts shares an edge and the tri-junction faces $ABD$, $BCD$, $CAD$ sit at the corners of $D$. The state is $\rho_{ABCD}$ (eq. (127)).
--
--   **Fig. 11 Y-partition at scale $n$.** The hexagon $|x_1|,|x_2|,|x_1+x_2|<n+1$ cut into three sectors by the rays at $0^\circ,120^\circ,240^\circ$ from the central face $T_0$, which has two vertices in each sector.
--
--   **Formalization Note** The patches are placed on tori large enough never to reach the seam ($\Lambda_{6n+6}$, $\Lambda_{3n+6}$); the patch state depends only on the faces inside the region. All interfaces run along lattice lines through face centres, which contain no vertex. Channels are given in Choi–Kraus form (`WildeQIT.QChannel`); Definition 3's unitaries with local ancillas give the same maps by Stinespring dilation.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, p. 8 (Definition 3), p. 33 (Definition 9, eq. (126)), p. 34 (Fig. 6), p. 35 (eq. (127)), p. 52 (Fig. 11)

import Mathlib
import Definitions.hex_9a.hex_bf.Def_ManyBodyChirality_Purification
import Definitions.hex_6a.hex_2f.Def_ManyBodyChirality_Honeycomb
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

open Matrix

namespace ManyBodyChirality

/-!
# Patch states, the Fig. 6 four-partition, the Fig. 11 Y-partition and `n`-partite chirality

T. D. Ellison et al., *Many-body chirality of topological stabilizer states*, arXiv:2606.20472v1,
Definition 3 (p. 8), Definition 9 (eq. (126), p. 33), Fig. 6 (p. 34), eq. (127) and Section 4.1
(p. 35), Fig. 11 (p. 52).

* For a finite region `X` of the lattice, `ρ_X = Tr_{X^c} ρ` is the stabilizer mixed state of the
  plaquette stabilizers fully supported in `X` (p. 35: "The stabilizer group `S_ABCD` for `ρ_ABCD`
  is generated solely by face stabilizers `S_f` that are fully supported within the region
  `ABCD`").
* **Definition 9.** `ρ` is `n`-partite chiral under the partition `A₁ ⋯ A_n` if there is no
  channel `Q = ⊗_j Q_{A_j}` with `Q(ρ) = ρ*`, each `Q_{A_j}` an arbitrary channel on `A_j`.

**Formalization Note.**
* Regions are taken inside a honeycomb torus large enough that they never reach its seam; the
  patch state depends only on the faces inside the region. Coordinates are `relPos (0,0)`
  (multiples of `a₁, a₂` relative to the face `(0,0)`); lines `x₁ = const`, `x₂ = const`,
  `x₁ + x₂ = const` with integer constants pass through face centres and contain no vertex.
* **Fig. 6 partition at scale `n`** (a reading of the figure): `ABCD` is the hexagon
  `|x₁|, |x₂|, |x₁ + x₂| < 3n + 1` (on the torus `Λ_{6n+6}`), `E` the rest. `D` is the central
  triangle `x₁ > -n, x₂ > -n, x₁ + x₂ < n`; the three rays continuing its sides (pinwheel) cut
  the rest into `A = {x₁ < -n, x₂ > -n}`, `B = {x₁ > -n, x₁ + x₂ > n}`,
  `C = {x₂ < -n, x₁ + x₂ < n}`. Every pair of `A, B, C, D` shares an edge (`AB`, `BC`, `CA`
  along the rays; `AD`, `BD`, `CD` along the sides of `D`), the tri-junctions `ABD`, `BCD`, `CAD`
  are the faces at the corners of `D`, and every interface runs through face centres.
* **Fig. 11 Y-partition at scale `n`**: the hexagon `|x₁|, |x₂|, |x₁ + x₂| < n + 1` (on the torus
  `Λ_{3n+6}`) cut by the rays at `0°, 120°, 240°` from the central face `T₀ = (0, 0)` (`sector3`),
  so the three sectors meet at `T₀`, which has two vertices in each.
* Parts are indexed by `Fin N`; the product channel `⊗_j Q_{A_j}` is given by Kraus operators
  `K_α = ⊗_j K^{(j)}_{α_j}` from the published `WildeQIT.QChannel` (Choi–Kraus form, which covers
  every channel on a finite-dimensional system). Definition 3's form (unitaries `U_{A_j R_j}` with
  local ancillas, then a partial trace) gives the same channels by Stinespring dilation.
-/

/-- The qudit sites of a region `X`. -/
abbrev Site {m : ℕ} (X : Finset (Vert m)) := {v // v ∈ X}

/-- The plaquette stabilizer `S_f` restricted to the sites of `X` (meaningful when the face lies
in `X`). -/
noncomputable def patchFaceStab (d : ℕ) (k : ℤ) {m : ℕ} (X : Finset (Vert m)) (f : Face m) :
    Matrix (Site X → ZMod d) (Site X → ZMod d) ℂ :=
  prodOp fun v : Site X => if v.1 ∈ faceVerts f then sitePauli d k (color f) v.1.1 else 1

/-- The edge operator `g_e` restricted to the sites of `X`. -/
noncomputable def patchEdgeOp (d : ℕ) (k : ℤ) {m : ℕ} (X : Finset (Vert m)) (e : Edge m) :
    Matrix (Site X → ZMod d) (Site X → ZMod d) ℂ :=
  prodOp fun v : Site X =>
    if v.1 = blackEnd e ∨ v.1 = whiteEnd e then sitePauli d k (missingColor e) v.1.1 else 1

/-- The reduced state `ρ_X`: the stabilizer mixed state of the faces fully inside `X`. -/
noncomputable def patchState (d : ℕ) [NeZero d] (k : ℤ) {m : ℕ} (X : Finset (Vert m)) :
    Matrix (Site X → ZMod d) (Site X → ZMod d) ℂ :=
  stabState d {O | ∃ f : Face m, faceVerts f ⊆ X ∧ O = patchFaceStab d k X f}

/-- `n`-partite product channel `⊗_j Q_{A_j}` applied to an operator on `X`; the part of a site
is `lab`. -/
noncomputable def productChannel {m N : ℕ} {d : ℕ} [NeZero d] {X : Finset (Vert m)}
    (lab : Site X → Fin N)
    (Q : ∀ j : Fin N, WildeQIT.QChannel ({v : Site X // lab v = j} → ZMod d)
      ({v : Site X // lab v = j} → ZMod d))
    (ρ : Matrix (Site X → ZMod d) (Site X → ZMod d) ℂ) :
    Matrix (Site X → ZMod d) (Site X → ZMod d) ℂ :=
  ∑ α : (∀ j, (Q j).ι),
    (Matrix.of fun x y => ∏ j, (Q j).K (α j) (fun v => x v.1) (fun v => y v.1)) * ρ *
      (Matrix.of fun x y => ∏ j, (Q j).K (α j) (fun v => x v.1) (fun v => y v.1))ᴴ

/-- **Definition 9 (`n`-partite chirality).** No product channel `⊗_j Q_{A_j}` maps `ρ` to `ρ*`. -/
def NPartiteChiral {m N : ℕ} {d : ℕ} [NeZero d] {X : Finset (Vert m)} (lab : Site X → Fin N)
    (ρ : Matrix (Site X → ZMod d) (Site X → ZMod d) ℂ) : Prop :=
  ¬ ∃ Q : ∀ j : Fin N, WildeQIT.QChannel ({v : Site X // lab v = j} → ZMod d)
      ({v : Site X // lab v = j} → ZMod d),
    productChannel lab Q ρ = conjM ρ

/-- The hexagon `|x₁|, |x₂|, |x₁ + x₂| < R` around the face `(0, 0)`. -/
def inHex {m : ℕ} (R : ℚ) (v : Vert m) : Prop :=
  let x := relPos (0 : Face m) v
  |x.1| < R ∧ |x.2| < R ∧ |x.1 + x.2| < R

instance {m : ℕ} (R : ℚ) (v : Vert m) : Decidable (inHex R v) := by
  unfold inHex; infer_instance

/-- The torus carrying the Fig. 6 patch of scale `n`: `Λ_{6n+6}`. -/
def fig6Torus (n : ℕ) : ℕ := 2 * n + 1

/-- The region `ABCD` of the Fig. 6 partition at scale `n`. -/
def fig6Region (n : ℕ) : Finset (Vert (fig6Torus n)) :=
  Finset.univ.filter fun v => inHex (3 * n + 1 : ℚ) v

/-- The four parts of the Fig. 6 partition at scale `n`: `0, 1, 2, 3` = `A, B, C, D`. -/
def fig6Part (n : ℕ) (v : Site (fig6Region n)) : Fin 4 :=
  let x := relPos (0 : Face (fig6Torus n)) v.1
  if -(n : ℚ) < x.1 ∧ -(n : ℚ) < x.2 ∧ x.1 + x.2 < n then 3
  else if x.1 < -(n : ℚ) ∧ -(n : ℚ) < x.2 then 0
  else if -(n : ℚ) < x.1 ∧ (n : ℚ) < x.1 + x.2 then 1
  else 2

/-- The `ℤ_d^{(k)}` state `ρ_ABCD` of the Fig. 6 patch at scale `n` (eq. (127)). -/
noncomputable def fig6State (d : ℕ) [NeZero d] (k : ℤ) (n : ℕ) :
    Matrix (Site (fig6Region n) → ZMod d) (Site (fig6Region n) → ZMod d) ℂ :=
  patchState d k (fig6Region n)

/-- The torus carrying the Fig. 11 patch of scale `n`: `Λ_{3n+6}`. -/
def yTorus (n : ℕ) : ℕ := n + 1

/-- The disk of the Fig. 11 Y-partition at scale `n`. -/
def yRegion (n : ℕ) : Finset (Vert (yTorus n)) :=
  Finset.univ.filter fun v => inHex (n + 1 : ℚ) v

/-- The three parts of the Y-partition (sectors around the central face `T₀ = (0,0)`). -/
def yPart (n : ℕ) (v : Site (yRegion n)) : Fin 3 := sector3 0 v.1

/-- The `ℤ_d^{(k)}` state of the Y-shaped patch at scale `n`. -/
noncomputable def yState (d : ℕ) [NeZero d] (k : ℤ) (n : ℕ) :
    Matrix (Site (yRegion n) → ZMod d) (Site (yRegion n) → ZMod d) ℂ :=
  patchState d k (yRegion n)

end ManyBodyChirality


