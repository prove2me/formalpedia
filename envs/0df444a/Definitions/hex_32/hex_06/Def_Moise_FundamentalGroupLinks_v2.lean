-- Prove2me | Definitions.hex_32.hex_06.Def_Moise_FundamentalGroupLinks_v2
-- name    : Moise_FundamentalGroupLinks_v2
-- status  : Definition
-- author  : @wojtek_politarczyk
-- created : 2026-12-18T13:43:11.348278+00:00
-- url     : https://prove2.me/theorems/3206d446-74a6-5a0b-a0da-afc4f1d470b3
-- title:
--   PL Paths, Simplicial H1, Polygonal Links, and Wirtinger Groups
-- statement:
--   Defines PL paths (`IsPLPathIn`), PL path homotopies (`IsPLHomotopyIn`), simplicial 1-homology (`SimplicialH1`), simple closed polygonal links in $\mathbb{R}^3$ (`PolygonalLink`, `PolygonalLink.mapIsometry`, `PolygonalLink.InGeneralPosition`), and finitely presented Wirtinger groups (`LinkDiagram`, `WirtingerGroup`).
-- source:
--   Moise, Geometric Topology in Dimensions 2 and 3 (GTM 47, 1977), Ch. 14–15

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex

namespace Moise

/-- A path `p : Path x₀ x₁` in `X ⊆ ℝⁿ` is **piecewise linear (PL)** if `[0, 1]` can be
partitioned into finitely many subintervals `[tᵢ, tᵢ₊₁]` on each of which `p` is affine. -/
def IsPLPathIn {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ x₁ : X}
    (p : Path x₀ x₁) : Prop :=
  ∃ (k : ℕ) (t : Fin (k + 1) → ℝ),
    t 0 = 0 ∧ t ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ StrictMono t ∧
    ∀ i : Fin k, ∃ (a b : EuclideanSpace ℝ (Fin n)),
      ∀ s : Set.Icc (0 : ℝ) 1,
        t i.castSucc ≤ s.1 → s.1 ≤ t i.succ →
        (p s).1 = s.1 • a + b

/-- A path homotopy `H : Path.Homotopy p q` in `X ⊆ ℝⁿ` is **piecewise linear (PL)** if there
exists a finite `EuclideanComplex 2` triangulating `[0, 1] × [0, 1]` such that `H` agrees with
an affine map on each simplex of the triangulation. -/
def IsPLHomotopyIn {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} {x₀ x₁ : X}
    {p q : Path x₀ x₁} (H : Path.Homotopy p q) : Prop :=
  ∃ (K : EuclideanComplex 2),
    K.IsFinite ∧
    K.polyhedron = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ''
      {v : Fin 2 → ℝ | v 0 ∈ Set.Icc (0 : ℝ) 1 ∧ v 1 ∈ Set.Icc (0 : ℝ) 1} ∧
    ∀ σ ∈ K.simplices, ∃ A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ (s t : Set.Icc (0 : ℝ) 1),
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s.1, t.1] ∈ σ.carrier →
        (H (s, t)).1 = A ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s.1, t.1])

section SimplicialHomology

/-- Canonical strict well-order relation on `EuclideanSpace ℝ (Fin n)`, used solely to orient
simplices consistently in `SimplicialH1`. -/
def rLT {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  WellOrderingRel x y

/-- Ordered `d`-simplices of a Euclidean complex `K`: strictly increasing `(d+1)`-tuples of
vertices contained in a simplex of `K`. -/
def OrderedSimplex {n : ℕ} (K : EuclideanComplex n) (d : ℕ) : Type :=
  {f : Fin (d + 1) → EuclideanSpace ℝ (Fin n) //
    (∀ i j, i < j → rLT (f i) (f j)) ∧
    ∃ σ ∈ K.simplices, ∀ i, f i ∈ σ.vertices}

/-- Simplicial `d`-chain group `C_d(K, ℤ)` with `Finsupp` addition. -/
abbrev SimplicialChain {n : ℕ} (K : EuclideanComplex n) (d : ℕ) : Type :=
  OrderedSimplex K d →₀ ℤ

/-- The `k`-th face of an ordered `(d+1)`-simplex of `K`. -/
def OrderedSimplex.face {n d : ℕ} {K : EuclideanComplex n}
    (s : OrderedSimplex K (d + 1)) (k : Fin (d + 2)) : OrderedSimplex K d :=
  ⟨s.1 ∘ k.succAbove,
   fun _i _j hij => s.2.1 _ _ (Fin.strictMono_succAbove k hij),
   let ⟨σ, hσ, hf⟩ := s.2.2; ⟨σ, hσ, fun i => hf (k.succAbove i)⟩⟩

/-- Simplicial boundary homomorphism `∂_{d+1} : C_{d+1}(K, ℤ) →+ C_d(K, ℤ)`. -/
noncomputable def simplicialBoundary {n d : ℕ} (K : EuclideanComplex n) :
    SimplicialChain K (d + 1) →+ SimplicialChain K d :=
  Finsupp.linearCombination ℤ (fun s : OrderedSimplex K (d + 1) =>
    ∑ k : Fin (d + 2), ((-1 : ℤ) ^ (k : ℕ)) • Finsupp.single (s.face k) (1 : ℤ)) |>.toAddMonoidHom

/-- Simplicial 1-homology group `H₁(K, ℤ) = ker ∂₁ / im ∂₂`. -/
noncomputable def SimplicialH1 {n : ℕ} (K : EuclideanComplex n) : Type :=
  (simplicialBoundary (d := 0) K).ker ⧸
    (AddMonoidHom.range (simplicialBoundary (d := 1) K)).comap
      (simplicialBoundary (d := 0) K).ker.subtype

noncomputable instance {n : ℕ} (K : EuclideanComplex n) : AddCommGroup (SimplicialH1 K) :=
  QuotientAddGroup.Quotient.addCommGroup _

end SimplicialHomology

section LinksAndWirtinger

/-- A closed polygon in `ℝ³` given by a cyclic list of `m ≥ 3` distinct vertices with no
self-intersections beyond adjacent shared endpoints. -/
structure Polygon3D where
  numVertices : ℕ
  three_le : 3 ≤ numVertices
  vertices : Fin numVertices → EuclideanSpace ℝ (Fin 3)
  vertices_injective : Function.Injective vertices

/-- The geometric carrier of a `Polygon3D`, as the union of its edges. -/
def Polygon3D.carrier (P : Polygon3D) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : Fin P.numVertices,
    segment ℝ (P.vertices i)
      (P.vertices ⟨(i.1 + 1) % P.numVertices, Nat.mod_lt _ (lt_of_lt_of_le (by decide) P.three_le)⟩)

/-- A polygonal link in `ℝ³` (Moise, Ch. 15): a finite union of disjoint simple closed
polygons in `ℝ³`. -/
structure PolygonalLink where
  components : List Polygon3D
  simple : ∀ P ∈ components, ∀ i j : Fin P.numVertices, i ≠ j →
    let hpos : 0 < P.numVertices := lt_of_lt_of_le (by decide) P.three_le
    let i' : Fin P.numVertices := ⟨(i.1 + 1) % P.numVertices, Nat.mod_lt _ hpos⟩
    let j' : Fin P.numVertices := ⟨(j.1 + 1) % P.numVertices, Nat.mod_lt _ hpos⟩
    (segment ℝ (P.vertices i) (P.vertices i') ∩ segment ℝ (P.vertices j) (P.vertices j')).Nonempty →
    (i' = j ∧ j' ≠ i ∧ segment ℝ (P.vertices i) (P.vertices i') ∩ segment ℝ (P.vertices j) (P.vertices j') = {P.vertices j}) ∨
    (j' = i ∧ i' ≠ j ∧ segment ℝ (P.vertices i) (P.vertices i') ∩ segment ℝ (P.vertices j) (P.vertices j') = {P.vertices i})
  pairwise_disjoint : components.Pairwise (fun P Q => Disjoint P.carrier Q.carrier)

/-- The image of a `Polygon3D` under a linear isometry of `ℝ³`. -/
noncomputable def Polygon3D.mapIsometry (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (P : Polygon3D) : Polygon3D where
  numVertices := P.numVertices
  three_le := P.three_le
  vertices i := R (P.vertices i)
  vertices_injective := R.injective.comp P.vertices_injective

private lemma segment_mapIsometry
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (a b : EuclideanSpace ℝ (Fin 3)) :
    segment ℝ (R a) (R b) = R '' segment ℝ a b := by
  ext y
  simp only [segment_eq_image, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(1 - t) • a + t • b, ⟨t, ht, rfl⟩, by simp [map_add, map_smul]⟩
  · rintro ⟨x, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, by simp [map_add, map_smul]⟩

private lemma Polygon3D.carrier_mapIsometry
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (P : Polygon3D) :
    (P.mapIsometry R).carrier = R '' P.carrier := by
  simp only [Polygon3D.carrier, Polygon3D.mapIsometry, Set.image_iUnion]
  congr 1; ext i
  rw [segment_mapIsometry]

/-- The image of a `PolygonalLink` under a linear isometry of `ℝ³`. -/
noncomputable def PolygonalLink.mapIsometry (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (L : PolygonalLink) : PolygonalLink where
  components := L.components.map (Polygon3D.mapIsometry R)
  simple := by
    intro P hP i j hij
    rcases List.mem_map.mp hP with ⟨Q, hQ, rfl⟩
    dsimp only [Polygon3D.mapIsometry]
    intro hne
    rw [segment_mapIsometry, segment_mapIsometry, ← Set.image_inter R.injective] at hne ⊢
    rcases hne with ⟨x, y, hy, _⟩
    rcases L.simple Q hQ i j hij ⟨y, hy⟩ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; refine ⟨h1, h2, ?_⟩; rw [h3, Set.image_singleton]
    · right; refine ⟨h1, h2, ?_⟩; rw [h3, Set.image_singleton]
  pairwise_disjoint := by
    refine L.pairwise_disjoint.map (Polygon3D.mapIsometry R) ?_
    intro P Q hdisj
    rw [Polygon3D.carrier_mapIsometry, Polygon3D.carrier_mapIsometry]
    exact hdisj.image (R.injective.injOn) (Set.subset_univ _) (Set.subset_univ _)

/-- The underlying subset of `ℝ³` of a `PolygonalLink`. -/
def PolygonalLink.carrier (L : PolygonalLink) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ P ∈ L.components, P.carrier

/-- A link diagram with `numArcs` overpasses and a list of crossings `(over, inUnder, outUnder, positive)`. -/
structure LinkDiagram where
  numArcs : ℕ
  crossings : List (Fin numArcs × Fin numArcs × Fin numArcs × Bool)

/-- The 4-letter Wirtinger relator `g_out * g_over^ε * g_in⁻¹ * g_over^(-ε)` associated to a crossing. -/
def wirtingerRelator {n : ℕ} (c : Fin n × Fin n × Fin n × Bool) : FreeGroup (Fin n) :=
  let (o, i, j, pos) := c
  let ε : ℤ := if pos then 1 else -1
  FreeGroup.of j * (FreeGroup.of o) ^ ε * (FreeGroup.of i)⁻¹ * (FreeGroup.of o) ^ (-ε)

/-- The Wirtinger group of a link diagram `D`: the finitely presented group generated by the arcs
of `D` modulo the crossing relators (Moise, Ch. 15, Theorem 15.4). -/
def WirtingerGroup (D : LinkDiagram) : Type :=
  PresentedGroup {w : FreeGroup (Fin D.numArcs) | ∃ c ∈ D.crossings, w = wirtingerRelator c}

instance (D : LinkDiagram) : Group (WirtingerGroup D) :=
  inferInstanceAs (Group (PresentedGroup _))

/-- Vertical projection `π : ℝ³ → ℝ²` onto the `xy`-plane `(x, y, z) ↦ (x, y)`. -/
def xyProj (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 0, p 1]

/-- A polygonal link `L` is in **general position** relative to the `z`-axis (Moise, Ch. 15, p. 101)
if no vertex projects onto the same `xy`-point as any other point of `L`, and no three distinct
points of `L` project onto the same `xy`-point. -/
def PolygonalLink.InGeneralPosition (L : PolygonalLink) : Prop :=
  (∀ P ∈ L.components, ∀ i : Fin P.numVertices, ∀ q ∈ L.carrier,
    xyProj q = xyProj (P.vertices i) → q = P.vertices i) ∧
  (∀ p q r : EuclideanSpace ℝ (Fin 3),
    p ∈ L.carrier → q ∈ L.carrier → r ∈ L.carrier →
    xyProj p = xyProj q → xyProj q = xyProj r →
    p = q ∨ q = r ∨ p = r)

end LinksAndWirtinger

end Moise


