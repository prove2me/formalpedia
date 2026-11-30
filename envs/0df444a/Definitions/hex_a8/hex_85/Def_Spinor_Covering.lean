-- Prove2me | Definitions.hex_a8.hex_85.Def_Spinor_Covering
-- name    : Spinor_Covering
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:33:27.6533+00:00
-- url     : https://prove2.me/theorems/a885f076-7839-57b0-a6ce-e192e7b2a425
-- title:
--   Covering
-- statement:
--   Definitions and structural lemmas for Covering, from Arthur742Ramos (see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned SpinorLean: Real and Complex Spinor Representations and Split-Levi Spin Isometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
set_option autoImplicit false
namespace Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)
section AlgebraicallyClosed
variable [IsAlgClosed K]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
end AlgebraicallyClosed
end Spinor


