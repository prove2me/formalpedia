-- Prove2me | solution 1 for DensityHalesJewett.firstFailurePiece_density_sums
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:22.550877+00:00
-- url     : https://prove2.me/submissions/e187037c-9dd9-4e16-95b4-976bfc6bef41

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_4b.hex_e0.Thm_DensityHalesJewett_firstFailurePiece_biUnion
public import Theorems.hex_0c.hex_55.Thm_DensityHalesJewett_firstFailurePiece_pairwiseDisjoint
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ}
    {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (C : Fin k → Finset X) :
    (∑ i, ((firstFailurePiece C i).dens : ℝ)) =
        (((IsInsensitive.intersection C)ᶜ).dens : ℝ) ∧
      (∑ i, ((A ∩ firstFailurePiece C i).dens : ℝ)) =
        ((A ∩ (IsInsensitive.intersection C)ᶜ).dens : ℝ) := by
  constructor
  · have h := Finset.dens_biUnion (s := Finset.univ) (t := firstFailurePiece C) <|
      Finset.pairwiseDisjoint_coe.mp <| by
        simpa only [Finset.coe_univ] using firstFailurePiece_pairwiseDisjoint C
    rw [firstFailurePiece_biUnion] at h
    rw [← NNRat.cast_sum]
    exact congrArg (fun q : ℚ≥0 ↦ (q : ℝ)) h.symm
  · have hpairwise :
        (Set.univ : Set (Fin k)).PairwiseDisjoint fun i ↦
          (A ∩ firstFailurePiece C i : Set X) :=
      (firstFailurePiece_pairwiseDisjoint C).mono_on fun _ _ ↦
        Set.inter_subset_right
    have h := Finset.dens_biUnion (s := Finset.univ)
      (t := fun i ↦ A ∩ firstFailurePiece C i) <|
        Finset.pairwiseDisjoint_coe.mp <| by
          simpa only [Finset.coe_univ, Finset.coe_inter] using hpairwise
    rw [← Finset.inter_biUnion, firstFailurePiece_biUnion] at h
    rw [← NNRat.cast_sum]
    exact congrArg (fun q : ℚ≥0 ↦ (q : ℝ)) h.symm
end DensityHalesJewett
