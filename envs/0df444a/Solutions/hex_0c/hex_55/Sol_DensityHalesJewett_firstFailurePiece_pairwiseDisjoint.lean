-- Prove2me | solution 1 for DensityHalesJewett.firstFailurePiece_pairwiseDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:02.060691+00:00
-- url     : https://prove2.me/submissions/fb0181f9-892f-40f7-8b26-58bba3f09ad6

module
public import Definitions.hex_83.hex_ba.Def_DensityHalesJewett_DensityIncrement_CorrelatedFibers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.NNRat.BigOperators
public import Definitions.hex_27.hex_14.Def_DensityHalesJewett_DensityIncrement_StructuredCorrelation
public import Theorems.hex_bb.hex_21.Thm_DensityHalesJewett_firstFailurePiece_disjoint_of_lt

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
namespace DensityHalesJewett
theorem _root_.solution {k : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (C : Fin k → Finset X) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint fun i ↦ (firstFailurePiece C i : Set X) := by
  intro i _ j _ hij
  obtain hij | hji := lt_or_gt_of_ne hij
  · exact firstFailurePiece_disjoint_of_lt C hij
  · exact (firstFailurePiece_disjoint_of_lt C hji).symm
end DensityHalesJewett
