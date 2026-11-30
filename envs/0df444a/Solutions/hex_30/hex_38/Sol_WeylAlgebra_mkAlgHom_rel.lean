-- Prove2me | solution 1 for WeylAlgebra.mkAlgHom_rel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:04:22.627001+00:00
-- url     : https://prove2.me/submissions/af21c02f-6895-4ae5-b489-3ce3f94e72ad

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs

set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution {x y : FreeAlgebra R (σ ⊕ σ)} (h : Rel R σ x y) :
    mkAlgHom R σ x = mkAlgHom R σ y :=
  RingQuot.mkAlgHom_rel R h
end WeylAlgebra
