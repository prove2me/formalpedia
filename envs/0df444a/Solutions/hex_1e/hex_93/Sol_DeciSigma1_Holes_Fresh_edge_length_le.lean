-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.edge_length_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T14:39:55.637348+00:00
-- url     : https://prove2.me/submissions/e49e4ded-e452-4289-9468-e0c9035d4928

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_f1.hex_df.Def_LeanPool_DeciSigma1_Holes_Fresh_ChannelPreservation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Definitions.hex_06.hex_4d.Def_LeanPool_DeciSigma1_Holes_Fresh_Bound
public import Theorems.hex_49.hex_7a.Thm_DeciSigma1_Holes_Fresh_exists_blockDeletion
public import Theorems.hex_dc.hex_42.Thm_DeciSigma1_Holes_Fresh_not_exists_blockDeletion_of_minimalFresh
public import Theorems.hex_16.hex_ce.Thm_DeciSigma1_Holes_Fresh_topLevel_le


set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α}
variable {S : Type} [Fintype S] [DecidableEq S] {T : Table α S k}
namespace DeciSigma1.Holes.Fresh
theorem _root_.solution (hsl : IsMinimalFresh T W) {t : ℕ} (ht : t ≤ topLevel W) (e : Edge W t) :
    e.endDepth - e.startDepth ≤ edgeLengthBound k (Fintype.card S) := by
  by_contra h
  have hn := topLevel_le hsl.1
  have hm := Nat.mul_le_mul_left k (Nat.sub_le (Fintype.card S) 1)
  exact not_exists_blockDeletion_of_minimalFresh hsl
      (exists_blockDeletion hsl.1 (by omega) e (by omega))
end DeciSigma1.Holes.Fresh
