-- Prove2me | Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
-- name    : StdSimplexMeasure_Intrinsic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:51:32.630048+00:00
-- url     : https://prove2.me/theorems/b50e7ad0-8154-48df-949a-a5adb7cf0ba5
-- title:
--   Intrinsic
-- statement:
--   Definitions and structural lemmas for Intrinsic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Intrinsic.lean

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section
open scoped Classical
namespace Convexity.StdSimplex
variable {R : Type*} [Semiring R] [PartialOrder R]
variable {ι : Type*} [Fintype ι]
def coordinates (s : StdSimplex R ι) : ι → R := fun i => s.weights i
def coordinateSet (R : Type*) (ι : Type*) [Semiring R] [PartialOrder R] [Fintype ι] :
    Set (ι → R) := {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}
theorem coordinates_mem (s : StdSimplex R ι) : coordinates s ∈ coordinateSet R ι := by
  refine ⟨s.nonneg, ?_⟩
  simpa [coordinates, Finsupp.sum_fintype] using s.total
def ofCoordinates (u : ι → R) (hu : u ∈ coordinateSet R ι) : StdSimplex R ι where
  weights := Finsupp.equivFunOnFinite.symm u
  nonneg i := by simpa using hu.1 i
  total := by simpa [Finsupp.sum_fintype] using hu.2
@[simp] theorem coordinates_ofCoordinates (u : ι → R) (hu : u ∈ coordinateSet R ι) :
    coordinates (ofCoordinates u hu) = u := rfl
@[simp] theorem ofCoordinates_coordinates (s : StdSimplex R ι) :
    ofCoordinates (coordinates s) (coordinates_mem s) = s := by
  ext i
  rfl
omit [Fintype ι] in
theorem coordinates_injective : Function.Injective (coordinates (R := R) (ι := ι)) := by
  intro s t h
  ext i
  exact congrFun h i
def coordinateEquiv : StdSimplex R ι ≃ coordinateSet R ι where
  toFun s := ⟨coordinates s, coordinates_mem s⟩
  invFun u := ofCoordinates u.1 u.2
  left_inv := ofCoordinates_coordinates
  right_inv _ := rfl
theorem mem_Icc_of_mem_coordinateSet [IsOrderedAddMonoid R]
    {u : ι → R} (hu : u ∈ coordinateSet R ι) (i : ι) : u i ∈ Set.Icc 0 1 :=
  ⟨hu.1 i, hu.2 ▸ Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)⟩
section Topology
variable [TopologicalSpace R] [OrderClosedTopology R] [ContinuousAdd R]
variable (R ι) in
theorem isClosed_coordinateSet : IsClosed (coordinateSet R ι) := by
  have hset : coordinateSet R ι =
      (⋂ i, {u : ι → R | 0 ≤ u i}) ∩ {u | ∑ i, u i = 1} := by ext; simp [coordinateSet]
  rw [hset]
  exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_eq (by fun_prop) continuous_const)
variable (R ι) in
theorem isCompact_coordinateSet [CompactIccSpace R] [IsOrderedAddMonoid R] :
    IsCompact (coordinateSet R ι) :=
  isCompact_Icc.of_isClosed_subset (isClosed_coordinateSet R ι)
    (fun _ hu => ⟨fun i => hu.1 i, fun i => (mem_Icc_of_mem_coordinateSet hu i).2⟩)
instance [CompactIccSpace R] [IsOrderedAddMonoid R] : CompactSpace (coordinateSet R ι) :=
  isCompact_iff_compactSpace.mp (isCompact_coordinateSet R ι)
end Topology
instance finiteCoordinateTopology [TopologicalSpace R] (I : Type*) [Fintype I] :
    TopologicalSpace (StdSimplex R I) :=
  TopologicalSpace.induced coordinates inferInstance
theorem isEmbedding_coordinates [TopologicalSpace R] :
    Topology.IsEmbedding (coordinates (R := R) (ι := ι)) :=
  ⟨⟨rfl⟩, coordinates_injective⟩
@[fun_prop] theorem continuous_coordinates [TopologicalSpace R] :
    Continuous (coordinates (R := R) (ι := ι)) :=
  isEmbedding_coordinates.continuous
def coordinateHomeomorph [TopologicalSpace R] : StdSimplex R ι ≃ₜ coordinateSet R ι where
  toEquiv := coordinateEquiv
  continuous_toFun := continuous_coordinates.subtype_mk _
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact continuous_subtype_val
instance [TopologicalSpace R] [OrderClosedTopology R] [ContinuousAdd R]
    [CompactIccSpace R] [IsOrderedAddMonoid R] : CompactSpace (StdSimplex R ι) :=
  coordinateHomeomorph.symm.compactSpace
instance : MeasurableSpace (StdSimplex ℝ ι) := borel _
instance : BorelSpace (StdSimplex ℝ ι) := ⟨rfl⟩
end Convexity.StdSimplex
end


