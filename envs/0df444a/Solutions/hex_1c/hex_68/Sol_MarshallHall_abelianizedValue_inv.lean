-- Prove2me | solution 1 for MarshallHall.abelianizedValue_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:08.184384+00:00
-- url     : https://prove2.me/submissions/e67e7e13-b6fe-4c20-9620-0aa8f39f2a57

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
theorem _root_.solution {α : Type u} (x : FreeGroup α) :
    abelianizedValue x⁻¹ = -abelianizedValue x := by
  change Additive.ofMul (Abelianization.of x⁻¹) = _
  rw [map_inv]
  rfl
end MarshallHall
