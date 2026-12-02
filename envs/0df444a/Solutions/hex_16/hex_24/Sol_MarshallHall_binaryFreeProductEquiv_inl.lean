-- Prove2me | solution 1 for MarshallHall.binaryFreeProductEquiv_inl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:07.081974+00:00
-- url     : https://prove2.me/submissions/76741104-9b43-4b26-93a9-30de4aac3fe7

import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko

set_option autoImplicit true
universe u
noncomputable section
open Monoid.Coprod
open MarshallHall
namespace MarshallHall
theorem _root_.solution {α β : Type u} (x : FreeGroup α) :
    binaryFreeProductEquiv (α := α) (β := β) (Monoid.Coprod.inl x) =
      FreeGroup.map Sum.inl x := by
  have hmap :
      (binaryFreeProductToFree (α := α) (β := β)).comp
          (factorInclusionLeft (α := α) (β := β)) = FreeGroup.map Sum.inl := by
    apply FreeGroup.ext_hom
    intro a
    simp [binaryFreeProductToFree, factorInclusionLeft]
  change binaryFreeProductToFree (factorInclusionLeft x) = FreeGroup.map Sum.inl x
  exact congrArg (fun f : FreeGroup α →* FreeGroup (α ⊕ β) => f x) hmap
end MarshallHall
