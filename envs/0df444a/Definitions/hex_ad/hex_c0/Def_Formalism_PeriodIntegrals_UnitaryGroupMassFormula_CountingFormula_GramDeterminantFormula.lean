-- Prove2me | Definitions.hex_ad.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramDeterminantFormula
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramDeterminantFormula
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T08:08:21.199665+00:00
-- url     : https://prove2.me/theorems/adc063c1-8a55-4e3e-8cf3-b7994ed88a7b
-- title:
--   Gram Determinant Formula
-- statement:
--   Definitions and structural lemmas for Gram Determinant Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramDeterminantFormula.lean

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.R6
section Generic
variable {K : Type*} [Field K]
end Generic
open Formalism.L2.SG.CntLocal Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end PI.UnitaryGroupMassFormula.CntFormula.R6


