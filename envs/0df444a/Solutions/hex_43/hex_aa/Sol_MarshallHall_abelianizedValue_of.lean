-- Prove2me | solution 1 for MarshallHall.abelianizedValue_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:54:08.574333+00:00
-- url     : https://prove2.me/submissions/81d7ad36-b285-453f-82f0-f5fadc8a52f4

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
theorem _root_.solution {α : Type u} (a : α) :
    abelianizedValue (FreeGroup.of a) = FreeAbelianGroup.of a := rfl
end MarshallHall
