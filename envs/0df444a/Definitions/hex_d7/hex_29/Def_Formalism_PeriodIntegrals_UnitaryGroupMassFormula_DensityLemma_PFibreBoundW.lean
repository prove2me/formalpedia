-- Prove2me | Definitions.hex_d7.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundW
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundW
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:05:45.184059+00:00
-- url     : https://prove2.me/theorems/d729813f-8ca0-4147-a5cb-9d4e5795eacd
-- title:
--   PFibre Bound W
-- statement:
--   Definitions and structural lemmas for PFibre Bound W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundW.lean

import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
namespace PI.UnitaryGroupMassFormula.DLm
namespace NBk
variable {k r : ℕ}
end NBk
end PI.UnitaryGroupMassFormula.DLm


