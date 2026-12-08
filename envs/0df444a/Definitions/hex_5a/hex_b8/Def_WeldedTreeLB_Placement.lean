-- Prove2me | Definitions.hex_5a.hex_b8.Def_WeldedTreeLB_Placement
-- name    : WeldedTreeLB_Placement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:03.34851+00:00
-- url     : https://prove2.me/theorems/5ab8ab8b-98df-50ee-bf12-96edd9129623
-- title:
--   Sectors, the independent placement model μ_i, anchor spaces K_i, K_σ, good placements, D_ϕ, S_σ, M_σ, and the Appendix-A events and spaces
-- statement:
--   Section 3.4 and Appendix A.
--
--   - Abstract cores, sectors $\sigma$ (top labels + cores $C_1,\dots,C_q$), databases in a sector (same $P_{\mathrm{top}}$ and isomorphic core forest), the sector's color-word span $H_\sigma$ and clipped span $H^{x,c}_\sigma$.
--   - $\Omega$ (vertices in blocks), the kernel $Q_c$ (74), free and forced cores, entry leaves, allowed anchors, $\theta_i$ and the law $\mu_i$ (75), $\mu=\bigotimes\mu_i$.
--   - $L^2(\mu)$ represented by $f\mapsto\sqrt\mu f$; $L^2(X_{i,a})$, $K_i$, $K_\sigma=\bigotimes K_i$ (76); the sum map $F_i$ on the external direct sum (99); normalized anchor indicators $b_{i,a,v}$ (105); conditional probabilities.
--   - Ordinary components, good placements, $G_\sigma$, $D_\phi$, $e_c(\phi)$, $S_{0,\sigma}$, $S_\sigma$, $M_\sigma=G_\sigma S_\sigma$ (77), (108)-(111), and the identification (113).
--   - Events $I_i$, $J_{ij}$, spaces $B_{ij}$, $B$, $K_0=K\cap B^\perp$ (125); entry event $E_u$, $J_{i,u}$, $J$ (134); overflow event $E$, $U=L^2(X_{j,r})$, $J$ (139)-(140); assumption (115); the "requires a weld step" predicate of Lemma A.5(4); tensoring with an untouched register.
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Section 3.4, eqs. (72)-(77), pp. 18-19; Appendix A, eqs. (99)-(111), (125), (134), (139), pp. 30-41

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead

/-!
# Sectors and the independent placement model

Section 3.4 (eqs. (72)–(77), pp. 18–19) and Appendix A (eqs. (99)–(111), (125), (134), (139),
pp. 30–41) of arXiv:2609.26712v1: sectors, the placement law `μ_i`, the anchor spaces `L²(X_{i,a})`,
`K_i`, `K_σ`, good placements, `D_φ`, `S_σ`, `M_σ = G_σ S_σ`, the identification (113), the
normalized anchor indicators (105), the collision events and spaces of A.2, and the clipping events and
spaces of A.3.

Functions on placements are represented in `L²(μ)` through the isometry `f ↦ √μ · f` into the
Euclidean space on placements (so `μ`-null functions are identified with `0`, as in `L²`).
-/

namespace WeldedTreeLB

open scoped ComplexConjugate

variable {n : ℕ}

instance (n : ℕ) : DecidablePred (InBlocks (n := n)) := fun v =>
  inferInstanceAs (Decidable (n / 2 ≤ v.depth))

/-- An abstract marked, edge-colored core: vertices `Fin m`, a colored adjacency and marks. -/
structure AbsCore (n : ℕ) where
  /-- The number of vertices `|C_i|`. -/
  m : ℕ
  /-- Colored adjacency. -/
  adj : Color → Fin m → Fin m → Prop
  /-- Marks. -/
  mark : Fin m → Option (Lbl n)

/-- A sector (p. 18): the labels outside the blocks and the abstract marked, edge-colored core
forest `C_1, …, C_q`. -/
structure Sector (n : ℕ) where
  /-- The fixed labels outside the blocks. -/
  top : Vert n → Option (Lbl n)
  /-- The number of cores. -/
  q : ℕ
  /-- The cores. -/
  core : Fin q → AbsCore n

/-- The abstract vertices of a sector, `⊔_i C_i`. -/
abbrev Sector.AV (σ : Sector n) := Σ i : Fin σ.q, Fin (σ.core i).m

/-- The core forest of a sector as an abstract forest. -/
def Sector.forest (σ : Sector n) : AbsForest n σ.AV where
  vert := Set.univ
  adj := fun c x y => ∃ (i : Fin σ.q) (a b : Fin (σ.core i).m), x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧
    (σ.core i).adj c a b
  mark := fun x => (σ.core x.1).mark x.2

/-- The total size `∑_i |C_i|` of a sector. -/
def Sector.size (σ : Sector n) : ℕ := ∑ i, (σ.core i).m

/-- A database lies in the sector: same top labels and the same abstract core forest (p. 18). -/
def InSector (σ : Sector n) (D : WDb n) : Prop := ptop D = σ.top ∧ (dbForest D).Iso σ.forest

/-- The color-word states of the sector: nonzero color-word states supported in it. -/
def IsSectorState (σ : Sector n) (d : Desc n) : Prop :=
  d.WF ∧ (Mset d).Nonempty ∧ ∀ D ∈ Mset d, InSector σ D

/-- `H_σ`, the color-word span of the sector (p. 18). -/
noncomputable def Hsec (σ : Sector n) : Submodule ℂ (Hil (WDb n)) :=
  Submodule.span ℂ {v | ∃ d, IsSectorState σ d ∧ v = ketAB d}

/-- The databases of the sector: those in the support of one of its color-word states. -/
def SectorDb (σ : Sector n) (D : WDb n) : Prop := ∃ d, IsSectorState σ d ∧ D ∈ Mset d

/-- `H^{x,c}_σ`, the span of the clipped states (70) of the sector's color-word states. -/
noncomputable def HsecClip (σ : Sector n) (x : Lbl n) (c : Color) : Submodule ℂ (Hil (WDb n)) :=
  Submodule.span ℂ {v | ∃ d, IsSectorState σ d ∧ v = clippedKet d x c}

/-! ### One core: placements, the law `μ_i`, anchors -/

/-- Neighbors in an abstract core. -/
def AbsCore.Nbr (C : AbsCore n) (a b : Fin C.m) : Prop := ∃ c, C.adj c a b

/-- A leaf of an abstract core: exactly one neighbor. -/
def AbsCore.IsLeaf (C : AbsCore n) (a : Fin C.m) : Prop := ∃! b, C.Nbr a b

/-- A free core: all its leaves are marked (a singleton marked core is free) (p. 31). -/
def AbsCore.Free (C : AbsCore n) : Prop := ∀ a, C.IsLeaf a → C.mark a ≠ none

/-- The entry leaf of a forced core: its unmarked leaf (p. 18). -/
def AbsCore.IsEntry (C : AbsCore n) (a : Fin C.m) : Prop := C.IsLeaf a ∧ C.mark a = none

/-- Allowed anchor vertices `I_i`: every vertex of a free core, the entry leaf of a forced core
(p. 19). -/
def AbsCore.Anchor (C : AbsCore n) (a : Fin C.m) : Prop := C.Free ∨ C.IsEntry a

/-- `Ω`: the embedded vertices in blocks, including block roots (p. 18). -/
abbrev Om (n : ℕ) := {v : Vert n // InBlocks v}

open Classical in
/-- The kernel `Q_c(u, v)` (eq. (74), p. 18): `1` for an ordinary `c`-edge inside a block, `K_c⁻¹`
for eligible (non-`c`) leaves on opposite sides, `0` otherwise. -/
noncomputable def Qk (n : ℕ) (c : Color) (u v : Om n) : ℝ :=
  if treeNbr u.1 c = some v.1 then 1
  else if ∃ (a b : NonC n c) (s : Bool), u.1 = leafV n s a.1 ∧ v.1 = leafV n (!s) b.1 then
    ((Kc n c : ℝ))⁻¹
  else 0

/-- The placements `ϕ_i : C_i → Ω` of core `i`. -/
abbrev PlC (σ : Sector n) (i : Fin σ.q) := Fin (σ.core i).m → Om n

open Classical in
/-- `θ_i` (p. 19): `1` for a free core; for a forced core, `1` iff the entry leaf is placed at a leaf
eligible for the color of its incident edge. -/
noncomputable def theta (σ : Sector n) (i : Fin σ.q) (φ : PlC σ i) : ℝ :=
  if (σ.core i).Free then 1
  else if ∀ a, (σ.core i).IsEntry a → ∀ c b, (σ.core i).adj c a b →
      (φ a).1.depth = n ∧ leafColor n (φ a).1.leafIdx ≠ c then 1 else 0

open Classical in
/-- The unnormalized placement weight `θ_i ∏_{ab ∈ E(C_i)} Q_{c(ab)}(ϕ_i(a), ϕ_i(b))` (eq. (75)). -/
noncomputable def wCore (σ : Sector n) (i : Fin σ.q) (φ : PlC σ i) : ℝ :=
  theta σ i φ * ∏ a, ∏ b, ∏ c,
    if a < b ∧ (σ.core i).adj c a b then Qk n c (φ a) (φ b) else 1

/-- The placement law `μ_i = w_i / Z_i` (eq. (75), p. 19). -/
noncomputable def muC (σ : Sector n) (i : Fin σ.q) (φ : PlC σ i) : ℝ :=
  wCore σ i φ / ∑ ψ, wCore σ i ψ

/-- The vector `√μ_i · f ∈ ℂ^{placements}` representing `f ∈ L²(μ_i)`. -/
noncomputable def vecC (σ : Sector n) (i : Fin σ.q) (f : PlC σ i → ℂ) : Hil (PlC σ i) :=
  WithLp.toLp 2 fun φ => (Real.sqrt (muC σ i φ) : ℂ) * f φ

/-- `L²(X_{i,a})`: the functions of the coordinate `X_{i,a} = ϕ_i(a)` (p. 19). -/
noncomputable def L2X (σ : Sector n) (i : Fin σ.q) (a : Fin (σ.core i).m) :
    Submodule ℂ (Hil (PlC σ i)) :=
  Submodule.span ℂ (Set.range fun g : Om n → ℂ => vecC σ i fun φ => g (φ a))

/-- `K_i = ∑_{a ∈ I_i} L²(X_{i,a})` (eq. (76), p. 19). -/
noncomputable def Ki (σ : Sector n) (i : Fin σ.q) : Submodule ℂ (Hil (PlC σ i)) :=
  ⨆ (a : Fin (σ.core i).m) (_ : (σ.core i).Anchor a), L2X σ i a

/-- `Pr_{μ_i}[X_{i,a} = v]`. -/
noncomputable def probAt (σ : Sector n) (i : Fin σ.q) (a : Fin (σ.core i).m) (v : Om n) : ℝ := by
  classical
  exact ∑ φ ∈ Finset.univ.filter (fun φ : PlC σ i => φ a = v), muC σ i φ

/-- An allowed anchor `X_{i,a} = v`: `a ∈ I_i` and the value has positive probability (p. 31). -/
def AllowedAnchor (σ : Sector n) (i : Fin σ.q) (a : Fin (σ.core i).m) (v : Om n) : Prop :=
  (σ.core i).Anchor a ∧ 0 < probAt σ i a v

/-- The normalized anchor indicator `b_{i,a,v} = 1{X_{i,a} = v} / √Pr[X_{i,a} = v]` (eq. (105)). -/
noncomputable def bInd (σ : Sector n) (i : Fin σ.q) (a : Fin (σ.core i).m) (v : Om n) :
    Hil (PlC σ i) := by
  classical
  exact vecC σ i fun φ => if φ a = v then ((Real.sqrt (probAt σ i a v))⁻¹ : ℂ) else 0

/-- The conditional probability `Pr_{μ_i}[B | X_{i,a} = v]`. -/
noncomputable def condProbC (σ : Sector n) (i : Fin σ.q) (B : PlC σ i → Prop)
    (a : Fin (σ.core i).m) (v : Om n) : ℝ := by
  classical
  exact (∑ φ ∈ Finset.univ.filter (fun φ : PlC σ i => B φ ∧ φ a = v), muC σ i φ) / probAt σ i a v

/-! ### All cores: the product law, `K_σ`, good placements, `D_ϕ`, `S_σ`, `M_σ` -/

/-- The placements `ϕ = (ϕ_1, …, ϕ_q)` of the whole sector. -/
abbrev Pl (σ : Sector n) := (i : Fin σ.q) → PlC σ i

/-- The product law `μ = ⊗_i μ_i` (eq. (76)). -/
noncomputable def muP (σ : Sector n) (φ : Pl σ) : ℝ := ∏ i, muC σ i (φ i)

/-- The vector `√μ · f` representing `f ∈ L²(μ)`. -/
noncomputable def vecP (σ : Sector n) (f : Pl σ → ℂ) : Hil (Pl σ) :=
  WithLp.toLp 2 fun φ => (Real.sqrt (muP σ φ) : ℂ) * f φ

/-- The span of the products `∏_i f_i(ϕ_i)` with each `f_i` in the prescribed per-core set (a tensor
product of per-core spaces inside `L²(μ)`). -/
noncomputable def prodSpan (σ : Sector n) (S : (i : Fin σ.q) → Submodule ℂ (Hil (PlC σ i))) :
    Submodule ℂ (Hil (Pl σ)) :=
  Submodule.span ℂ {v | ∃ f : (i : Fin σ.q) → PlC σ i → ℂ,
    (∀ i, vecC σ i (f i) ∈ S i) ∧ v = vecP σ fun φ => ∏ i, f i (φ i)}

/-- `K_σ = ⊗_i K_i` (eq. (76), p. 19). -/
noncomputable def Ksec (σ : Sector n) : Submodule ℂ (Hil (Pl σ)) := prodSpan σ (Ki σ)

/-- The image of an abstract vertex under a placement. -/
def img (σ : Sector n) (φ : Pl σ) (x : σ.AV) : Vert n := (φ x.1 x.2).1

/-- An abstract edge of color `c` that the placement maps to an ordinary edge. -/
def OrdEdge (σ : Sector n) (φ : Pl σ) (x y : σ.AV) : Prop :=
  ∃ c, σ.forest.adj c x y ∧ treeNbr (img σ φ x) c = some (img σ φ y)

/-- Two abstract vertices lie in the same ordinary component of the placement. -/
def SameOrd (σ : Sector n) (φ : Pl σ) : σ.AV → σ.AV → Prop :=
  Relation.ReflTransGen fun x y => OrdEdge σ φ x y ∨ OrdEdge σ φ y x

/-- A good placement (p. 19, p. 33): a placement of positive `μ`-probability (the only placements
for which p. 33 defines ordinary and weld edges and hence ordinary components) in which distinct
ordinary components, within or between cores, occupy distinct blocks. -/
def Good (σ : Sector n) (φ : Pl σ) : Prop :=
  0 < muP σ φ ∧ ∀ x y, blockOf (img σ φ x) = blockOf (img σ φ y) → SameOrd σ φ x y

open Classical in
/-- `G_σ`, multiplication by the indicator of good placements. -/
noncomputable def Gop (σ : Sector n) : Op (Pl σ) := diagProj (Good σ)

open Classical in
/-- `e_c(ϕ)`: the number of abstract `c`-edges mapped to weld edges (p. 19). -/
noncomputable def eCount (σ : Sector n) (φ : Pl σ) (c : Color) : ℕ :=
  ∑ i, ((Finset.univ.filter fun ab : Fin (σ.core i).m × Fin (σ.core i).m =>
    ab.1 < ab.2 ∧ (σ.core i).adj c ab.1 ab.2 ∧
      treeNbr (φ i ab.1).1 c ≠ some (φ i ab.2).1).card)

/-- `S_{0,σ}(ϕ) = ∏_c (K_c^{e_c(ϕ)} / (K_c)_{e_c(ϕ)})^{1/2}` (eqs. (77), (109)). -/
noncomputable def S0 (σ : Sector n) (φ : Pl σ) : ℝ :=
  ∏ c : Color, Real.sqrt (((Kc n c : ℝ) ^ eCount σ φ c) /
    (Nat.descFactorial (Kc n c) (eCount σ φ c) : ℝ))

open Classical in
/-- `S_σ = S_{0,σ} / max_{good} S_{0,σ}` on good placements and `1` off the good set
(eqs. (77), (110)). -/
noncomputable def Sfun (σ : Sector n) (φ : Pl σ) : ℝ :=
  if Good σ φ then
    (if h : (Finset.univ.filter (Good σ)).Nonempty then
      S0 σ φ / (Finset.univ.filter (Good σ)).sup' h (S0 σ) else 1)
  else 1

/-- Multiplication by `S_σ`. -/
noncomputable def Sop (σ : Sector n) : Op (Pl σ) :=
  ofMat (Matrix.diagonal fun φ => ((Sfun σ φ : ℝ) : ℂ))

/-- `M_σ = G_σ S_σ` (eqs. (77), (111)). -/
noncomputable def Mop (σ : Sector n) : Op (Pl σ) := Gop σ * Sop σ

open Classical in
/-- The label function `P_ϕ` of a placement: the fixed top labels and the labels at the images of the
core marks. -/
noncomputable def Pphi (σ : Sector n) (φ : Pl σ) (v : Vert n) : Option (Lbl n) :=
  match σ.top v with
  | some l => some l
  | none =>
    if h : ∃ x, img σ φ x = v ∧ σ.forest.mark x ≠ none then σ.forest.mark (Classical.choose h)
    else none

/-- `D_ϕ = (P_ϕ, W_ϕ)` (p. 33): the database recording the top labels, the labels at the images of
the core marks, and the images of the abstract edges mapped to weld edges. -/
def Realizes (σ : Sector n) (φ : Pl σ) (D : WDb n) : Prop :=
  (∀ v, D.1 v = Pphi σ φ v) ∧
  ∀ (c : Color) (a a' : NonC n c), D.2 c a = some a' ↔
    ∃ x y, σ.forest.adj c x y ∧ img σ φ x = leafV n false a.1 ∧ img σ φ y = leafV n true a'.1

open Classical in
/-- The identification (113): `f ↦ ∑_{ϕ good} √μ(ϕ) f(ϕ) |D_ϕ⟩`, on vectors `√μ · f`. -/
noncomputable def iota (σ : Sector n) (v : Hil (Pl σ)) : Hil (WDb n) :=
  ∑ φ : Pl σ, ∑ D : WDb n, if Good σ φ ∧ Realizes σ φ D then v φ • ket D else 0

/-! ### Appendix A.1.1: the sum maps `F_i` -/

/-- An element of the external direct sum `⨁_{a ∈ I_i} L²(X_{i,a})` (eq. (99)): a family with
`α a ∈ L²(X_{i,a})` for allowed anchor vertices and `α a = 0` otherwise. -/
def IsDirectSumElt (σ : Sector n) (i : Fin σ.q) (α : Fin (σ.core i).m → Hil (PlC σ i)) : Prop :=
  ∀ a, (σ.core i).Anchor a ∧ α a ∈ L2X σ i a ∨ α a = 0

/-- The sum map `F_i((f_a)_a) = ∑_a f_a` (eq. (99)). -/
noncomputable def Fsum (σ : Sector n) (i : Fin σ.q) (α : Fin (σ.core i).m → Hil (PlC σ i)) :
    Hil (PlC σ i) :=
  ∑ a, α a

/-- The squared norm `∑_a ‖f_a‖²` of the external direct sum. -/
noncomputable def dsNormSq (σ : Sector n) (i : Fin σ.q) (α : Fin (σ.core i).m → Hil (PlC σ i)) :
    ℝ :=
  ∑ a, ‖α a‖ ^ 2

/-- The two-core placement space with the law `μ_i ⊗ μ_j`, and the vector `√(μ_i μ_j) · g`. -/
noncomputable def vec2 (σ : Sector n) (i j : Fin σ.q) (g : PlC σ i × PlC σ j → ℂ) :
    Hil (PlC σ i × PlC σ j) :=
  WithLp.toLp 2 fun φ => (Real.sqrt (muC σ i φ.1 * muC σ j φ.2) : ℂ) * g φ

/-- `S ⊗ T` inside `L²(μ_i ⊗ μ_j)`. -/
noncomputable def tens2 (σ : Sector n) (i j : Fin σ.q) (S : Submodule ℂ (Hil (PlC σ i)))
    (T : Submodule ℂ (Hil (PlC σ j))) : Submodule ℂ (Hil (PlC σ i × PlC σ j)) :=
  Submodule.span ℂ {v | ∃ (f : PlC σ i → ℂ) (g : PlC σ j → ℂ), vecC σ i f ∈ S ∧ vecC σ j g ∈ T ∧
    v = vec2 σ i j fun φ => f φ.1 * g φ.2}

/-! ### Appendix A.2: collision events and spaces (eq. (125)) -/

/-- Same ordinary component within one core, for a placement of that core. -/
def SameOrdC (σ : Sector n) (i : Fin σ.q) (φ : PlC σ i) : Fin (σ.core i).m → Fin (σ.core i).m → Prop :=
  Relation.ReflTransGen fun a b => ∃ c, ((σ.core i).adj c a b ∨ (σ.core i).adj c b a) ∧
    (treeNbr (φ a).1 c = some (φ b).1 ∨ treeNbr (φ b).1 c = some (φ a).1)

/-- `I_i`: distinct ordinary components of core `i` occupy the same block (p. 36). -/
def EvI (σ : Sector n) (i : Fin σ.q) (φ : PlC σ i) : Prop :=
  ∃ a b, blockOf (φ a).1 = blockOf (φ b).1 ∧ ¬ SameOrdC σ i φ a b

/-- `J_ij`: cores `i` and `j` have a common block (p. 36). -/
def EvJ (σ : Sector n) (i j : Fin σ.q) (φ : PlC σ i × PlC σ j) : Prop :=
  ∃ a b, blockOf (φ.1 a).1 = blockOf (φ.2 b).1

/-- `B_ij ⊆ K_i ⊗ K_j`: the span of the products `b_{i,a,v} ⊗ b_{j,b,w}` of allowed anchors whose
positions lie in the same block (p. 37). -/
noncomputable def Bij (σ : Sector n) (i j : Fin σ.q) : Submodule ℂ (Hil (PlC σ i × PlC σ j)) :=
  Submodule.span ℂ {v | ∃ a va b vb, AllowedAnchor σ i a va ∧ AllowedAnchor σ j b vb ∧
    blockOf va.1 = blockOf vb.1 ∧
    v = WithLp.toLp 2 fun φ : PlC σ i × PlC σ j => bInd σ i a va φ.1 * bInd σ j b vb φ.2}

open Classical in
/-- `B = ∑_{i<j} B_ij ⊗ ⨂_{k ∉ {i,j}} K_k` (eq. (125)), inside `L²(μ)`. -/
noncomputable def Bsp (σ : Sector n) : Submodule ℂ (Hil (Pl σ)) :=
  Submodule.span ℂ {v | ∃ (i j : Fin σ.q) (a : Fin (σ.core i).m) (va : Om n)
    (b : Fin (σ.core j).m) (vb : Om n) (f : (k : Fin σ.q) → PlC σ k → ℂ), i < j ∧
    AllowedAnchor σ i a va ∧ AllowedAnchor σ j b vb ∧ blockOf va.1 = blockOf vb.1 ∧
    (∀ k, k ≠ i → k ≠ j → vecC σ k (f k) ∈ Ki σ k) ∧
    v = vecP σ fun φ => (if φ i a = va then ((Real.sqrt (probAt σ i a va))⁻¹ : ℂ) else 0) *
      (if φ j b = vb then ((Real.sqrt (probAt σ j b vb))⁻¹ : ℂ) else 0) *
      ∏ k ∈ Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j), f k (φ k)}

/-- `K_0 = K ∩ B^⊥` (eq. (125)). -/
noncomputable def K0 (σ : Sector n) : Submodule ℂ (Hil (Pl σ)) := Ksec σ ⊓ (Bsp σ)ᗮ

/-! ### Appendix A.3: the clipping events and spaces -/

/-- Core `i` visits the block `β` (side, index). -/
def VisitsBlock (σ : Sector n) (i : Fin σ.q) (β : Bool × ℕ) (φ : PlC σ i) : Prop :=
  ∃ a, blockOf (φ a).1 = some β

open Classical in
/-- `E_u`: multiplication by the indicator that at least one core occupies the block `β` (p. 39). -/
noncomputable def EentryOp (σ : Sector n) (β : Bool × ℕ) : Op (Pl σ) :=
  diagProj fun φ : Pl σ => ∃ i, VisitsBlock σ i β (φ i)

/-- `J_{i,u}`: the span of the allowed indicators `b_{i,a,v}` with `v ∈ B_u` (p. 39). -/
noncomputable def Jiu (σ : Sector n) (i : Fin σ.q) (β : Bool × ℕ) : Submodule ℂ (Hil (PlC σ i)) :=
  Submodule.span ℂ {w | ∃ a v, AllowedAnchor σ i a v ∧ blockOf v.1 = some β ∧ w = bInd σ i a v}

open Classical in
/-- `J = ∑_i J_{i,u} ⊗ ⨂_{k ≠ i} K_k` (eq. (134)). -/
noncomputable def Jentry (σ : Sector n) (β : Bool × ℕ) : Submodule ℂ (Hil (Pl σ)) :=
  ⨆ i : Fin σ.q, prodSpan σ fun k => if k = i then Jiu σ k β else Ki σ k

open Classical in
/-- The overflow event `E` at the abstract vertex `r` of core `j` with color `c` (p. 39): `X_{j,r}` is
a block root and `c` is the color of its parent edge, which leaves the block. -/
noncomputable def EoverOp (σ : Sector n) (j : Fin σ.q) (r : Fin (σ.core j).m) (c : Color) :
    Op (Pl σ) :=
  diagProj fun φ : Pl σ => (φ j r).1.depth = n / 2 ∧ parentColor (n / 2) (φ j r).1.idx = c

open Classical in
/-- `J = U ⊗ ⨂_{k ≠ j} K_k` with `U = L²(X_{j,r})` in the `j`-th position (eqs. (139), (140)). -/
noncomputable def Jover (σ : Sector n) (j : Fin σ.q) (r : Fin (σ.core j).m) :
    Submodule ℂ (Hil (Pl σ)) :=
  prodSpan σ fun k => if h : k = j then h ▸ L2X σ j r else Ki σ k

/-- The image under the identification (113) of `M J + (I − E) M K` (eqs. (136), (143)). -/
def clipForm (σ : Sector n) (J K : Submodule ℂ (Hil (Pl σ))) (E : Op (Pl σ)) : Set (Hil (WDb n)) :=
  {h | ∃ g ∈ J, ∃ f ∈ K, h = iota σ (Mop σ g) + iota σ ((1 - E) (Mop σ f))}


/-! ### Further notation for the Appendix-A statements -/

/-- The conditional probability `Pr_{μ_i ⊗ μ_j}[B | X_{i,a} = v, X_{j,b} = w]`. -/
noncomputable def condProb2 (σ : Sector n) (i j : Fin σ.q) (B : PlC σ i × PlC σ j → Prop)
    (a : Fin (σ.core i).m) (v : Om n) (b : Fin (σ.core j).m) (w : Om n) : ℝ := by
  classical
  exact (∑ φ ∈ Finset.univ.filter (fun φ : PlC σ i × PlC σ j => B φ ∧ φ.1 a = v ∧ φ.2 b = w),
    muC σ i φ.1 * muC σ j φ.2) / (probAt σ i a v * probAt σ j b w)

/-- `x ∈ S ⊗ ℋ(R)`: the span of `v ⊗ r` with `v ∈ S` (tensoring with an untouched register `R`). -/
noncomputable def tensR {X : Type} (S : Submodule ℂ (Hil X)) (R : Type) :
    Submodule ℂ (Hil (X × R)) :=
  Submodule.span ℂ {u | ∃ v ∈ S, ∃ r : Hil R, u = tens v r}

open Classical in
/-- The identification (113) tensored with the identity on an untouched register `R`. -/
noncomputable def iotaR (σ : Sector n) (R : Type) [Fintype R] [DecidableEq R]
    (v : Hil (Pl σ × R)) : Hil (WDb n × R) :=
  ∑ φ : Pl σ, ∑ D : WDb n, ∑ ρ : R,
    if Good σ φ ∧ Realizes σ φ D then v (φ, ρ) • ket (D, ρ) else 0

/-- The standing assumption (115) of Appendix A for a sector: `t ≥ 1`, `∑_i |C_i| ≤ t` and
`τ = t²/N^{1/4} ≤ 1/64`. -/
def Assume115 (σ : Sector n) (t : ℕ) : Prop :=
  1 ≤ t ∧ σ.size ≤ t ∧ (t : ℝ) ^ 2 / ((2 : ℝ) ^ n) ^ ((1 : ℝ) / 4) ≤ 1 / 64

/-- Each abstract core of the sector is one component of the core forest: it is nonempty and
connected (p. 18: the cores `C_1, …, C_q` are the components of the abstract core forest). -/
def Sector.CoresConnected (σ : Sector n) : Prop :=
  ∀ i : Fin σ.q, 0 < (σ.core i).m ∧ ∀ a b : Fin (σ.core i).m, Relation.ReflTransGen (σ.core i).Nbr a b

/-- The sector arises from a color-word state ("a fixed sector"), and its cores `C_1, …, C_q` are
the components of the abstract core forest (nonempty and connected). -/
def Sector.Realized (σ : Sector n) : Prop := σ.CoresConnected ∧ ∃ d, IsSectorState σ d

/-- Tracing the abstract path from `a` to `r` starting at `v` requires a weld step: in every
positive-probability placement with `X_{i,a} = v`, `a` and `r` lie in different ordinary components
(Lemma A.5(4), p. 36). -/
def RequiresWeld (σ : Sector n) (i : Fin σ.q) (a : Fin (σ.core i).m) (v : Om n)
    (r : Fin (σ.core i).m) : Prop :=
  ∀ φ : PlC σ i, φ a = v → 0 < muC σ i φ → ¬ SameOrdC σ i φ a r

end WeldedTreeLB


