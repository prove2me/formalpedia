-- Prove2me | solution 1 for P2M_WeylAlgebra___injective_3b142988bf65
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:39:37.090624+00:00
-- url     : https://prove2.me/submissions/917dc24e-c7f0-40c6-95bd-f41b14d04870

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
public import Theorems.hex_e2.hex_47.Thm_P2M_WeylAlgebra_rep___apply_fdd9bafd92c6
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
variable (R σ)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution : Function.Injective (ι R σ) := by
  intro p q h
  simpa [rep_ι_apply] using congrArg (fun z => rep R σ z 1) h
end WeylAlgebra
