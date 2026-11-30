-- Prove2me | Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
-- name    : Spinor_SpinRep
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T05:57:53.039076+00:00
-- url     : https://prove2.me/theorems/3dcc5983-388f-5299-8a62-4c69a682bf7e
-- title:
--   Spin Rep
-- statement:
--   Definitions and structural lemmas for Spin Rep, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/SpinRep.lean

import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot


set_option autoImplicit false
namespace Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
def spinRepresentation : spinGroup Q →* Module.End R (SpinorModule (R := R) (M := M) Q) :=
  (cliffordAction Q).toRingHom.toMonoidHom.comp (SubmonoidClass.subtype (spinGroup Q))
theorem spinRepresentation_injective : Function.Injective (spinRepresentation Q) := by
  intro x y h
  apply Subtype.ext
  apply cliffordAction_injective (Q := Q)
  exact h
instance : MulAction (spinGroup Q) (SpinorModule (R := R) (M := M) Q) :=
  MulAction.compHom (SpinorModule (R := R) (M := M) Q) (spinRepresentation Q)
@[simp]
theorem spin_smul_def (x : spinGroup Q) (v : SpinorModule (R := R) (M := M) Q) :
    x • v = spinRepresentation Q x v := rfl
instance : FaithfulSMul (spinGroup Q) (SpinorModule (R := R) (M := M) Q) where
  eq_of_smul_eq_smul := by
    intro x y hxy
    apply spinRepresentation_injective (Q := Q)
    apply LinearMap.ext
    intro v
    exact hxy v
end Spinor


