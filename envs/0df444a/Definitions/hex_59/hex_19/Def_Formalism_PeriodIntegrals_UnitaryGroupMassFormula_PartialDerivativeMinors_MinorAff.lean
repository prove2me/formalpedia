-- Prove2me | Definitions.hex_59.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_MinorAff
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_MinorAff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T05:01:03.234717+00:00
-- url     : https://prove2.me/theorems/5919eb23-f313-4977-92da-53a344e28842
-- title:
--   Minor Aff
-- statement:
--   Definitions and structural lemmas for Minor Aff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/MinorAff.lean

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PI.EntAtD.W
open PI.EntAtD
section DerDet
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
end DerDet
end PI.EntAtD.W


