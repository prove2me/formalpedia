-- Prove2me | Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
-- name    : Spinor_CliffordNorm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T05:54:17.419276+00:00
-- url     : https://prove2.me/theorems/aa0650e4-7e48-580d-a77d-320bdecfd43f
-- title:
--   Clifford Norm
-- statement:
--   Definitions and structural lemmas for Clifford Norm, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
set_option autoImplicit false
namespace Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
def cliffordVectorProduct (Q : QuadraticForm R M) (l : List M) : CliffordAlgebra Q :=
  (l.map (CliffordAlgebra.ι Q)).prod
def cliffordVectorProductNormScalar (Q : QuadraticForm R M) (l : List M) : R :=
  (l.map fun m => -Q m).prod
abbrev InvertibleQuadraticVector (Q : QuadraticForm R M) :=
  {m : M // IsUnit (Q m)}
noncomputable def cliffordInvertibleVectorNormUnit (Q : QuadraticForm R M)
    (m : InvertibleQuadraticVector Q) : Rˣ :=
  -m.2.unit
noncomputable def cliffordInvertibleVectorProductNormUnit (Q : QuadraticForm R M)
    (l : List (InvertibleQuadraticVector Q)) : Rˣ :=
  (l.map (cliffordInvertibleVectorNormUnit Q)).prod
noncomputable def cliffordInvertibleVectorProductSpinorNormClass (Q : QuadraticForm R M)
    (l : List (InvertibleQuadraticVector Q)) :
    Rˣ ⧸ MonoidHom.range (powMonoidHom (α := Rˣ) 2) :=
  cliffordInvertibleVectorProductNormUnit Q l
end Spinor


