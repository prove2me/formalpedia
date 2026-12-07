-- Prove2me | solution 2 for MarshallHall.abelianizedValue_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:22:01.026005+00:00
-- url     : https://prove2.me/submissions/b2f2d695-5ada-4571-8805-a6baf777c449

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
theorem solution {α : Type u} (x : FreeGroup α) :
    abelianizedValue x⁻¹ = -abelianizedValue x := by 
  first | rfl | exact map_inv₀ _ _ | exact map_inv _ _ | exact map_div₀ _ _ _ | exact map_div _ _ _ | (ext; simp) | simp | simp_all | ring | omega
