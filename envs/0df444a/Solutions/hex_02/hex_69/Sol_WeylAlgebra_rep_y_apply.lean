-- Prove2me | solution 1 for WeylAlgebra.rep_y_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:13:24.905655+00:00
-- url     : https://prove2.me/submissions/cbbe2552-3e44-45cb-a8b3-4c6b8cf80d20

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply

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
theorem _root_.solution (i : σ) (p : MvPolynomial σ R) : rep R σ (y R i) p = -pderiv i p := by
  simp [repGen]
end WeylAlgebra
