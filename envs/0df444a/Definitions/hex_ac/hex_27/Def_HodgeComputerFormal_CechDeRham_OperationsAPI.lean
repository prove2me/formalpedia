-- Prove2me | Definitions.hex_ac.hex_27.Def_HodgeComputerFormal_CechDeRham_OperationsAPI
-- name    : HodgeComputerFormal_CechDeRham_OperationsAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:15:15.904708+00:00
-- url     : https://prove2.me/theorems/ac277b37-b3c9-5567-aace-6229c123b40c
-- title:
--   HodgeComputer definitions: CechDeRham OperationsAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_OperationsAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Operations.lean

import Definitions.hex_68.hex_de.Def_HodgeComputerFormal_CechDeRham_OperationsCup
import Definitions.hex_0b.hex_7e.Def_HodgeComputerFormal_CechDeRham_OperationsAlt
import Theorems.hex_0c.hex_3f.Thm_HodgeComputer_Formal_CechDeRham_operations_alt_qi

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u

theorem cechAltIncl_isQuasiIso {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated] (U : FinAffineCover X) :
    (cechAltIncl sX U).IsQuasiIso :=
  HodgeComputer.Formal.CechDeRham.operations_alt_qi sX U

end HodgeComputer.CechDeRham


