-- Prove2me | Definitions.hex_13.hex_58.Def_Spinor_Isotropic
-- name    : Spinor_Isotropic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T05:54:32.414262+00:00
-- url     : https://prove2.me/theorems/1358e564-e499-51fd-8357-fcda59205ad2
-- title:
--   Isotropic
-- statement:
--   Definitions and structural lemmas for Isotropic, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Isotropic.lean

import Definitions.hex_79.hex_8a.Def_Spinor_Notation
set_option autoImplicit false
namespace QuadraticForm
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
def IsTotallyIsotropic (Q : QuadraticForm R M) (W : Submodule R M) : Prop :=
  ∀ x : W, Q x = 0
theorem IsTotallyIsotropic.map {Q : QuadraticForm R M} {W : Submodule R M} {M' : Type*}
    [AddCommGroup M'] [Module R M'] {Q' : QuadraticForm R M'}
    (hW : Q.IsTotallyIsotropic W) (e : Q.IsometryEquiv Q') :
    Q'.IsTotallyIsotropic (W.map e.toLinearMap) := by
  intro x
  rcases x with ⟨x, hx⟩
  rcases hx with ⟨y, hy, rfl⟩
  exact (e.map_app y).trans (hW ⟨y, hy⟩)
def IsMaximalTotallyIsotropic (Q : QuadraticForm R M) (W : Submodule R M) : Prop :=
  Q.IsTotallyIsotropic W ∧
    ∀ U : Submodule R M, Q.IsTotallyIsotropic U → W ≤ U → U = W
end QuadraticForm


