-- Prove2me | Definitions.hex_94.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameOp
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameOp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:53:28.335732+00:00
-- url     : https://prove2.me/theorems/942364a5-5389-5292-94f8-7fd8d4e3d693
-- title:
--   Frame Op
-- statement:
--   Definitions and structural lemmas for Frame Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FrameOp.lean

import Mathlib
import Definitions.hex_11.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FrameL
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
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
namespace PI.TermsAtPtFiniteW.FrameW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.TermsAtPtFiniteW.HeisW
  PI.TermsAtPtFiniteW.LeviW
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.TermsAtPtFiniteW.FrameW


