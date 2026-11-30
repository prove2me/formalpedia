-- Prove2me | Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:20.771424+00:00
-- url     : https://prove2.me/theorems/89bfbd37-901b-59a5-8f14-bbd48cf582db
-- title:
--   Second Dual Reduction
-- statement:
--   Definitions and structural lemmas for Second Dual Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SesquilinearRowSplitting/SecondDualReduction.lean

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
namespace PI.SRW
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
end Gen
end PI.SRW


