-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.noK5_noK33_of_isPlanar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:46:38.611735+00:00
-- url     : https://prove2.me/submissions/da5ff972-cd70-49a8-8863-35f136a0022d

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Theorems.hex_41.hex_aa.Thm_LeanPool_K5MinorFreeChoosability_cliqueMinorFree_five_of_isPlanar
public import Theorems.hex_6f.hex_10.Thm_LeanPool_K5MinorFreeChoosability_k33MinorFree_of_isPlanar
public import Theorems.hex_86.hex_0d.Thm_LeanPool_K5MinorFreeChoosability_cliqueMinorFree_iff_not_isMinor


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite V] (hG : IsPlanar G) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧ K33MinorFree G :=
  ⟨cliqueMinorFree_iff_not_isMinor.1 (cliqueMinorFree_five_of_isPlanar hG),
    k33MinorFree_of_isPlanar hG⟩
end LeanPool.K5MinorFreeChoosability
