-- Prove2me | Definitions.hex_a3.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocDegOneBelow
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LocDegOneBelow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:02:05.156916+00:00
-- url     : https://prove2.me/theorems/a382ac9a-9678-522d-bab5-dc5a5b833596
-- title:
--   Loc Deg One Below
-- statement:
--   Definitions and structural lemmas for Loc Deg One Below, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LocDegOneBelow.lean

import Mathlib
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_2f.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ValNatCastOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxRes
open NumberField IsDedekindDomain Ideal
section K
variable {K : Type} [Field K] [NumberField K]
end K
section FE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end FE
section Arith
variable {F : Type} [Field F] [NumberField F]
end Arith
end MassDataIdxRes


