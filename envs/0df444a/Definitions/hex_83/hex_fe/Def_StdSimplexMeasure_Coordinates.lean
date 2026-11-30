-- Prove2me | Definitions.hex_83.hex_fe.Def_StdSimplexMeasure_Coordinates
-- name    : StdSimplexMeasure_Coordinates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:37:51.175146+00:00
-- url     : https://prove2.me/theorems/83fea0dd-4604-461e-8e71-6200d9874b67
-- title:
--   Coordinates
-- statement:
--   Definitions and structural lemmas for Coordinates, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Coordinates.lean

module
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section StdSimplexCoordinates
variable {ι : Type*} [Fintype ι]
variable {R : Type*}
open scoped Classical
open Convexity
section Ring
variable [CommRing R]
abbrev stdSimplexAffineSet : Set (ι → R) :=
  fintypeAffineCoords ι R
abbrev stdSimplexAffineSubspace : AffineSubspace R (ι → R) :=
  fintypeAffineCoords ι R
@[simp] theorem mem_stdSimplexAffineSubspace_iff (x : ι → R) :
    x ∈ stdSimplexAffineSubspace (R := R) ↔ x ∈ stdSimplexAffineSet := by
  rfl
section StandardAffineBasis
variable [Nonempty ι]
def stdSimplexAffineVertex (i : ι) : fintypeAffineCoords ι R :=
  ⟨Pi.single i 1, mem_fintypeAffineCoords_iff_sum.mpr (by simp)⟩
omit [Nonempty ι] in
/-- The ambient coordinate of a standard affine vertex is a Kronecker delta. -/
@[simp] theorem stdSimplexAffineVertex_apply (i j : ι) :
    (stdSimplexAffineVertex (R := R) i : ι → R) j = if i = j then 1 else 0 := by
  change Pi.single i 1 j = _
  simp [Pi.single_apply, eq_comm]
local instance _p2m_local_instance_e294781b4a_93 : Nonempty (fintypeAffineCoords ι R) :=
  ⟨stdSimplexAffineVertex (Classical.choice ‹Nonempty ι›)⟩
@[simp] theorem stdSimplexAffineVertex_subtype_apply (i j : ι) :
    (fintypeAffineCoords ι R).subtype (stdSimplexAffineVertex (R := R) i) j =
      if i = j then 1 else 0 :=
  stdSimplexAffineVertex_apply i j
theorem affineIndependent_stdSimplexAffineVertex :
    AffineIndependent R (V := (fintypeAffineCoords ι R).direction)
      (stdSimplexAffineVertex (ι := ι) (R := R)) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ hw₁ hw₂ h
  apply funext
  intro j
  have hmap := congrArg (fintypeAffineCoords ι R).subtype h
  rw [Finset.univ.map_affineCombination _ _ hw₁,
    Finset.univ.map_affineCombination _ _ hw₂] at hmap
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw₁),
    Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hw₂)] at hmap
  have hj := congrFun hmap j
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    stdSimplexAffineVertex_subtype_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hj
theorem affineCombination_stdSimplexAffineVertex (u : fintypeAffineCoords ι R) :
    Finset.univ.affineCombination R (stdSimplexAffineVertex (ι := ι) (R := R)) u.1 = u := by
  have hu : ∑ i, u.1 i = 1 := mem_fintypeAffineCoords_iff_sum.mp u.2
  apply Subtype.ext
  change (fintypeAffineCoords ι R).subtype
    (Finset.univ.affineCombination R stdSimplexAffineVertex u.1) = u.1
  rw [Finset.univ.map_affineCombination _ _ hu]
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hu)]
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    stdSimplexAffineVertex_subtype_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
theorem affineSpan_stdSimplexAffineVertex :
    affineSpan R (V := (fintypeAffineCoords ι R).direction)
      (Set.range (stdSimplexAffineVertex (ι := ι) (R := R))) = ⊤ := by
  apply le_antisymm le_top
  intro u _
  have hu : ∑ i, u.1 i = 1 := mem_fintypeAffineCoords_iff_sum.mp u.2
  rw [← affineCombination_stdSimplexAffineVertex u]
  exact affineCombination_mem_affineSpan_of_nonempty hu _
def stdSimplexAffineBasis : AffineBasis ι R (fintypeAffineCoords ι R) :=
  ⟨stdSimplexAffineVertex, affineIndependent_stdSimplexAffineVertex,
    affineSpan_stdSimplexAffineVertex⟩
@[simp] theorem stdSimplexAffineBasis_apply (i : ι) :
    stdSimplexAffineBasis (R := R) i = stdSimplexAffineVertex i :=
  rfl
@[simp] theorem stdSimplexAffineBasis_coord (i : ι) (u : fintypeAffineCoords ι R) :
    (stdSimplexAffineBasis (R := R)).coord i u = u.1 i := by
  calc
    (stdSimplexAffineBasis (R := R)).coord i u =
        (stdSimplexAffineBasis (R := R)).coord i
          (Finset.univ.affineCombination R stdSimplexAffineBasis u.1) := by
      rw [show Finset.univ.affineCombination R stdSimplexAffineBasis u.1 = u by
        change Finset.univ.affineCombination R stdSimplexAffineVertex u.1 = u
        exact affineCombination_stdSimplexAffineVertex u]
    _ = u.1 i := by
      exact (stdSimplexAffineBasis (R := R)).coord_apply_combination_of_mem
        (Finset.mem_univ i) (mem_fintypeAffineCoords_iff_sum.mp u.2)
end StandardAffineBasis
def stdSimplexCoordProj (i : ι) (u : ι → R) :
    {j : ι // j ≠ i} → R :=
  fun j => u j
def stdSimplexCoordMap (i : ι) (x : {j : ι // j ≠ i} → R) : ι → R :=
  (Equiv.funSplitAt i R).symm (1 - ∑ j, x j, x)
@[simp] theorem stdSimplexCoordMap_apply_self (i : ι) (x : {j : ι // j ≠ i} → R) :
    stdSimplexCoordMap i x i = 1 - ∑ j, x j := by
  simp [stdSimplexCoordMap]
@[simp] theorem stdSimplexCoordMap_apply_of_ne (i j : ι) (h : j ≠ i)
    (x : {j : ι // j ≠ i} → R) :
    stdSimplexCoordMap i x j = x ⟨j, h⟩ := by
  simp [stdSimplexCoordMap, h]
@[simp] theorem sum_stdSimplexCoordMap (i : ι) (x : {j : ι // j ≠ i} → R) :
    ∑ j, stdSimplexCoordMap i x j = 1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    stdSimplexCoordMap_apply_self]
  have h : (∑ j : {j : ι // j ≠ i}, stdSimplexCoordMap i x j) = ∑ j, x j := by
    apply Finset.sum_congr rfl
    intro j _
    exact stdSimplexCoordMap_apply_of_ne i j j.property x
  rw [h]
  ring
@[simp] theorem stdSimplexCoordProj_coordMap
    (i : ι) (x : {j : ι // j ≠ i} → R) :
    stdSimplexCoordProj i (stdSimplexCoordMap i x) = x := by
  ext ⟨j, hj⟩
  simp [stdSimplexCoordProj, stdSimplexCoordMap, hj]
theorem stdSimplexCoordMap_coordProj
    (i : ι) {u : ι → R}
    (hu : u ∈ stdSimplexAffineSet) :
    stdSimplexCoordMap i (stdSimplexCoordProj i u) = u := by
  change u ∈ fintypeAffineCoords ι R at hu
  funext j
  by_cases hji : j = i
  · subst j
    rw [stdSimplexCoordMap_apply_self]
    change 1 - ∑ j : {j : ι // j ≠ i}, u j = u i
    have hsum := Fintype.sum_eq_add_sum_subtype_ne u i
    rw [mem_fintypeAffineCoords_iff_sum] at hu
    rw [hu] at hsum
    rw [hsum]
    ring
  · simp [stdSimplexCoordMap_apply_of_ne,
      stdSimplexCoordProj, hji]
def stdSimplexFreeCoordSwapLinear (i j : ι) (hij : i ≠ j) :
    ({q : ι // q ≠ i} → R) →ₗ[R] ({q : ι // q ≠ i} → R) :=
  let ji : {q : ι // q ≠ i} := ⟨j, Ne.symm hij⟩
  { toFun := fun x q => if q = ji then - ∑ r, x r else x q
    map_add' := by
      intro x y
      funext q
      by_cases hq : q = ji
      · simp [hq, Finset.sum_add_distrib]
        ring
      · simp [hq]
    map_smul' := by
      intro c x
      funext q
      by_cases hq : q = ji
      · simp [hq, Finset.mul_sum]
      · simp [hq] }
theorem sum_stdSimplexFreeCoordSwapLinear (i j : ι) (hij : i ≠ j)
    (x : {q : ι // q ≠ i} → R) :
    ∑ q, stdSimplexFreeCoordSwapLinear i j hij x q = -x ⟨j, Ne.symm hij⟩ := by
  let ji : {q : ι // q ≠ i} := ⟨j, Ne.symm hij⟩
  let L := stdSimplexFreeCoordSwapLinear (R := R) i j hij
  calc
    ∑ q, L x q = (∑ q ∈ Finset.univ.erase ji, L x q) + L x ji :=
      (Finset.sum_erase_add Finset.univ (fun q => L x q) (Finset.mem_univ ji)).symm
    _ = (∑ q ∈ Finset.univ.erase ji, x q) + (-∑ q, x q) := by
      congr 1
      · apply Finset.sum_congr rfl
        intro q hq
        simp [L, stdSimplexFreeCoordSwapLinear, ji, Finset.ne_of_mem_erase hq]
      · simp [L, stdSimplexFreeCoordSwapLinear, ji]
    _ = -x ji := by
      have hx := Finset.sum_erase_add Finset.univ x (Finset.mem_univ ji)
      rw [← hx]
      abel
def stdSimplexFreeCoordSwap (i j : ι) (hij : i ≠ j)
    (x : {q : ι // q ≠ i} → R) : {q : ι // q ≠ i} → R :=
  let ji : {q : ι // q ≠ i} := ⟨j, Ne.symm hij⟩
  (fun q => if q = ji then 1 else 0) + stdSimplexFreeCoordSwapLinear i j hij x
@[simp] theorem stdSimplexFreeCoordSwap_apply_ji (i j : ι) (hij : i ≠ j)
    (x : {q : ι // q ≠ i} → R) :
    stdSimplexFreeCoordSwap i j hij x ⟨j, Ne.symm hij⟩ = 1 - ∑ q, x q := by
  simp [stdSimplexFreeCoordSwap, stdSimplexFreeCoordSwapLinear]
  ring
@[simp] theorem stdSimplexFreeCoordSwap_apply_of_ne (i j : ι) (hij : i ≠ j)
    {x : {q : ι // q ≠ i} → R} {q : {q : ι // q ≠ i}} (hq : q ≠ ⟨j, Ne.symm hij⟩) :
    stdSimplexFreeCoordSwap i j hij x q = x q := by
  simp [stdSimplexFreeCoordSwap, stdSimplexFreeCoordSwapLinear, hq]
@[simp] theorem sum_stdSimplexFreeCoordSwap (i j : ι) (hij : i ≠ j)
    (x : {q : ι // q ≠ i} → R) :
    ∑ q, stdSimplexFreeCoordSwap i j hij x q = 1 - x ⟨j, Ne.symm hij⟩ := by
  simp_rw [stdSimplexFreeCoordSwap, Pi.add_apply]
  rw [Finset.sum_add_distrib, sum_stdSimplexFreeCoordSwapLinear]
  have hc : (∑ q : {q : ι // q ≠ i}, if q = (⟨j, Ne.symm hij⟩ : {q : ι // q ≠ i})
      then (1 : R) else 0) = 1 := by
    simpa using Finset.sum_ite_eq' Finset.univ (⟨j, Ne.symm hij⟩ : {q : ι // q ≠ i})
      (fun _ => (1 : R))
  rw [hc]
  ring
def stdSimplexCoordEquiv (i : ι) :
    ({j : ι // j ≠ i} → R) ≃ stdSimplexAffineSet (R := R) (ι := ι) where
  toFun x :=
    ⟨stdSimplexCoordMap i x,
      mem_fintypeAffineCoords_iff_sum.mpr (sum_stdSimplexCoordMap i x)⟩
  invFun u :=
    stdSimplexCoordProj i u.1
  left_inv x := by
    simp
  right_inv u := by
    apply Subtype.ext
    exact stdSimplexCoordMap_coordProj i u.property
end Ring
section OrderedRing
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]
def stdSimplexFreeCoords (i : ι) :
    Set ({j : ι // j ≠ i} → R) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}
end OrderedRing
namespace Convexity.StdSimplex
section OrderedRing
variable [CommRing R] [PartialOrder R] [IsOrderedRing R]
def equivFreeCoords (i : ι) :
    stdSimplexFreeCoords (R := R) i ≃ StdSimplex R ι where
  toFun x :=
    { weights := Finsupp.equivFunOnFinite.symm (stdSimplexCoordMap i x.1)
      nonneg := by
        intro j
        change 0 ≤ stdSimplexCoordMap i x.1 j
        by_cases hji : j = i
        · subst j
          rw [stdSimplexCoordMap_apply_self]
          exact sub_nonneg.mpr x.2.2
        · rw [stdSimplexCoordMap_apply_of_ne i j hji]
          exact x.2.1 ⟨j, hji⟩
      total := by
        simp [Finsupp.sum_fintype, sum_stdSimplexCoordMap] }
  invFun s :=
    ⟨stdSimplexCoordProj i (fun j ↦ s.weights j), by
      refine ⟨fun j ↦ s.nonneg j, ?_⟩
      have hs : ∑ j, s.weights j = 1 := by
        simpa [Finsupp.sum_fintype] using s.total
      rw [← hs, Fintype.sum_eq_add_sum_subtype_ne (fun j ↦ s.weights j) i]
      exact le_add_of_nonneg_left (s.nonneg i)⟩
  left_inv x := by
    apply Subtype.ext
    exact stdSimplexCoordProj_coordMap i x.1
  right_inv s := by
    apply StdSimplex.ext
    apply Finsupp.ext
    intro j
    change stdSimplexCoordMap i (stdSimplexCoordProj i (fun q ↦ s.weights q)) j = s.weights j
    exact congrFun (stdSimplexCoordMap_coordProj i <|
      mem_fintypeAffineCoords_iff_sum.mpr <| by
        simpa [Finsupp.sum_fintype] using s.total) j
end OrderedRing
end Convexity.StdSimplex
section RealTopology
theorem continuous_stdSimplexCoordMap (i : ι) :
    Continuous (stdSimplexCoordMap (R := ℝ) i) := by
  unfold stdSimplexCoordMap
  exact (Homeomorph.funSplitAt ℝ i).symm.continuous.comp
    (continuous_const.sub (continuous_finsetSum _ (fun j _ => continuous_apply j))
      |>.prodMk continuous_id)
omit [Fintype ι] in
/-- The real coordinate projection is continuous. -/
theorem continuous_stdSimplexCoordProj (i : ι) :
    Continuous (stdSimplexCoordProj (R := ℝ) i) := by
  exact continuous_pi (fun j => continuous_apply j.val)
def stdSimplexCoordHomeomorph (i : ι) :
    ({j : ι // j ≠ i} → ℝ) ≃ₜ stdSimplexAffineSet (R := ℝ) (ι := ι) where
  toEquiv := stdSimplexCoordEquiv (R := ℝ) i
  continuous_toFun :=
    (continuous_stdSimplexCoordMap i).subtype_mk _
  continuous_invFun :=
    (continuous_stdSimplexCoordProj i).comp continuous_subtype_val
end RealTopology
end StdSimplexCoordinates


