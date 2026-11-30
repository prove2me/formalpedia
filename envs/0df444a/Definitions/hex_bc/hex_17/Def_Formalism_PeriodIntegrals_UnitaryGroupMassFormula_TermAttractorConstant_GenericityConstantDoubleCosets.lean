-- Prove2me | Definitions.hex_bc.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:03:00.91128+00:00
-- url     : https://prove2.me/theorems/bc176de0-dcbd-5b7d-bd6f-d07cbeda8ff3
-- title:
--   Genericity Constant Double Cosets
-- statement:
--   Definitions and structural lemmas for Genericity Constant Double Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GenericityConstantDoubleCosets.lean

import Mathlib
import Definitions.hex_25.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GeneratorMemLocalLatticeBackward
import Definitions.hex_95.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_RelevanceConstantDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
set_option linter.style.haveILetI false
namespace PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
section GenAll
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
end GenAll
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.TermAttrConst.UnitaryGroupMassFormula


