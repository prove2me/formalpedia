-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.fl_coe_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:38:24.229301+00:00
-- url     : https://prove2.me/submissions/75f6f382-f62b-4779-840d-06fff5994bdd

import Mathlib
import Definitions.hex_ef.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFL
import Definitions.hex_27.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlCoeMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S Polynomial
open ValuativeRel
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] (a b : 𝒪[F]) :
    ((a * b : 𝒪[F]) : F) = (a : F) * b := rfl
end PI.UnitaryGroupMassFormula.CntFormula
