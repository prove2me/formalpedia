-- Prove2me | solution 1 for P2M_WeylAlgebra___commute_e8aba4235ddf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:30:22.925915+00:00
-- url     : https://prove2.me/submissions/2c3b9373-da19-48af-b378-95f3dd4c6143

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Theorems.hex_ca.hex_2d.Thm_commute_aevalComm_aevalComm

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
namespace WeylAlgebra
theorem _root_.solution (p q : MvPolynomial σ R) : Commute (η R σ p) (η R σ q) :=
  commute_aevalComm_aevalComm _ _ p q
end WeylAlgebra
