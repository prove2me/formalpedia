-- Prove2me | Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:09:53.371667+00:00
-- url     : https://prove2.me/theorems/1d52c223-18c6-573a-b6e5-cebdd04a1588
-- title:
--   Coord Base Change
-- statement:
--   Definitions and structural lemmas for Coord Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CoefficientBaseChange/CoordBaseChange.lean

import Mathlib
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace PI.CoefExt
section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W W₂ : Type} [AddCommGroup W] [Module K W]
  [AddCommGroup W₂] [Module K W₂]
end
end PI.CoefExt


