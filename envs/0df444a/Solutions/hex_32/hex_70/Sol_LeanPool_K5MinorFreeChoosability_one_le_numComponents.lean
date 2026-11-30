-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.one_le_numComponents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:09:10.216274+00:00
-- url     : https://prove2.me/submissions/e31eb890-17b2-4af4-a53f-e7257770caf3

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar

set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution {D : Type*} [Finite D] [Nonempty D] (σ α : Perm D) :
    1 ≤ numComponents σ α := by
  have : Nonempty (Quotient (compSetoid σ α)) := ⟨Quotient.mk _ (Classical.arbitrary D)⟩
  exact Nat.card_pos
end LeanPool.K5MinorFreeChoosability
