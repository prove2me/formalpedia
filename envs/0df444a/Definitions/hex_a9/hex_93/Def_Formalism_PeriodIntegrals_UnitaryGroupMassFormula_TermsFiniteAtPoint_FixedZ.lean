-- Prove2me | Definitions.hex_a9.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FixedZ
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FixedZ
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:05.524563+00:00
-- url     : https://prove2.me/theorems/a9937281-03cd-5fea-b6e4-7ae94cc58db4
-- title:
--   Fixed Z
-- statement:
--   Definitions and structural lemmas for Fixed Z, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/FixedZ.lean

import Mathlib
import Definitions.hex_2f.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_FixedRel
import Definitions.hex_d3.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ZhatIntegralHolds
import Definitions.hex_c3.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_SkewSolve
import Definitions.hex_d6.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFin
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_c1.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_PositiveWeightHolds
import Definitions.hex_dc.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ResFinAlt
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
namespace PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Gen
section D7
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end D7
end PI.TermsAtPtFiniteW


