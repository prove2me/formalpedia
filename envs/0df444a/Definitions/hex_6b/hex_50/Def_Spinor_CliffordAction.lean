-- Prove2me | Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
-- name    : Spinor_CliffordAction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T05:57:35.50813+00:00
-- url     : https://prove2.me/theorems/6b5056e8-b642-5ec5-b047-3bbfcb32390e
-- title:
--   Clifford Action
-- statement:
--   Definitions and structural lemmas for Clifford Action, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordAction.lean

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot


set_option autoImplicit false
namespace Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
def cliffordAction : CliffordAlgebra Q →ₐ[R] Module.End R (SpinorModule (R := R) (M := M) Q) :=
  (LinearEquiv.conjAlgEquiv R (CliffordAlgebra.equivExterior Q)).toAlgHom.comp
    (Algebra.lmul R (CliffordAlgebra Q))
@[simp]
theorem cliffordAction_apply (a : CliffordAlgebra Q) (x : SpinorModule (R := R) (M := M) Q) :
    cliffordAction Q a x =
      CliffordAlgebra.equivExterior Q (a * (CliffordAlgebra.equivExterior Q).symm x) := by
  simp [cliffordAction]
@[simp]
theorem cliffordAction_ι_sq (m : M) :
    cliffordAction Q (CliffordAlgebra.ι Q m) * cliffordAction Q (CliffordAlgebra.ι Q m) =
      algebraMap R (Module.End R (SpinorModule (R := R) (M := M) Q)) (Q m) := by
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes]
theorem cliffordAction_injective : Function.Injective (cliffordAction Q) := by
  intro a b h
  apply (CliffordAlgebra.equivExterior Q).injective
  have hEval :=
    congrArg
      (fun f : Module.End R (SpinorModule (R := R) (M := M) Q) =>
        f (CliffordAlgebra.equivExterior Q 1))
      h
  simpa [cliffordAction] using hEval
instance : Module (CliffordAlgebra Q) (SpinorModule (R := R) (M := M) Q) :=
  Module.compHom (SpinorModule (R := R) (M := M) Q) (cliffordAction Q).toRingHom
@[simp]
theorem clifford_smul_def (a : CliffordAlgebra Q) (x : SpinorModule (R := R) (M := M) Q) :
    a • x = cliffordAction Q a x := rfl
instance : FaithfulSMul (CliffordAlgebra Q) (SpinorModule (R := R) (M := M) Q) where
  eq_of_smul_eq_smul := by
    intro a b hab
    apply cliffordAction_injective (Q := Q)
    apply LinearMap.ext
    intro x
    exact hab x
end Spinor


