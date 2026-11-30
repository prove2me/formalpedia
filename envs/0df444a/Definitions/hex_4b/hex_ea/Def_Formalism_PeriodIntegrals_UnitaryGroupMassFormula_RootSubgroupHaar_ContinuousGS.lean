-- Prove2me | Definitions.hex_4b.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_ContinuousGS
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:22.202683+00:00
-- url     : https://prove2.me/theorems/4beaa9bb-c7b3-5381-8b87-4587d741262d
-- title:
--   Continuous GS
-- statement:
--   Definitions and structural lemmas for Continuous GS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupHaar/ContinuousGS.lean

import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
def gS (p : Point ℂ (r + 1)) (s' : rootPat p → ℂ) (q : rootPat p) (v : rootPat p → ℂ) : ℂ :=
  s' q + (vM (rootPat p) s' * vM (rootPat p) v) q.1.1 q.1.2
end PI.AmpRootHaarW


