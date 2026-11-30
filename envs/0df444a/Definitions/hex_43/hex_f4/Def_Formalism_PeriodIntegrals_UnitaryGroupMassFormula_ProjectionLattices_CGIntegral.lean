-- Prove2me | Definitions.hex_43.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_CGIntegral
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_CGIntegral
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T04:54:41.056367+00:00
-- url     : https://prove2.me/theorems/43f4ce60-8044-4b86-a574-68ab1e4f6733
-- title:
--   CGIntegral
-- statement:
--   Definitions and structural lemmas for CGIntegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProjectionLattices/CGIntegral.lean

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_6d.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_FinrankIntertw
import Definitions.hex_40.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_IsIntegralTraceOfPow
import Definitions.hex_12.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_MajAtZeroRight
import Definitions.hex_db.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProjectionLattices_StarMapTraceOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.Dv.GLP
open NumberField
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
def cG (T : GoodSet K G) (x : G) : K := ∑ s, cS T s x
end PI.Dv.GLP


