-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.cliqueMinorFree_five_of_isPlanar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:39:12.666396+00:00
-- url     : https://prove2.me/submissions/9ee368c0-95e6-473d-b965-9008355ae34d

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Theorems.hex_25.hex_e6.Thm_LeanPool_K5MinorFreeChoosability_not_isPlanar_K5
public import Theorems.hex_51.hex_72.Thm_LeanPool_K5MinorFreeChoosability_isPlanar_of_minorModel


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite V] (hG : IsPlanar G) : CliqueMinorFree G 5 :=
  fun ⟨M⟩ => not_isPlanar_K5 (isPlanar_of_minorModel hG M.toMinorModel)
end LeanPool.K5MinorFreeChoosability
