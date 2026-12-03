-- Prove2me | Definitions.hex_b2.hex_bd.Def_HodgeComputerFPT_GlobalOneForm_RegDvrLift
-- name    : HodgeComputerFPT_GlobalOneForm_RegDvrLift
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T19:00:08.371488+00:00
-- url     : https://prove2.me/theorems/b2bd2885-b5b7-544e-87dd-01e95824b217
-- title:
--   HodgeComputer definitions: GlobalOneForm RegDvrLift
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_RegDvrLift` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_81.hex_15.Def_HodgeComputerFPT_GlobalOneForm_Part4A

set_option autoImplicit false

open FptNormContactSeed FptNormContactMap

namespace FptGlobalOneForm

/-- Bundled Part 4B-2 Step 6b (`exists_dvr_lift_etaL`, depending ONLY on `Part4A`). -/
structure RegDvrLiftBundle : Prop where
  exists_dvr_lift_etaL : ∀ (D : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra K D] [Algebra D LGamma] [IsScalarTower K D LGamma] [IsFractionRing D LGamma]
    (_bD : Module.Basis (Fin 1) D (KaehlerDifferential K D)),
    ∃ ηD : KaehlerDifferential K D, KaehlerDifferential.map K K D LGamma ηD = etaL

end FptGlobalOneForm


