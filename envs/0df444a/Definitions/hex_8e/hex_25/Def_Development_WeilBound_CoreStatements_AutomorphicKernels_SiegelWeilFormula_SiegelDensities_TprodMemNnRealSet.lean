-- Prove2me | Definitions.hex_8e.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_TprodMemNnRealSet
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_TprodMemNnRealSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:01:29.597271+00:00
-- url     : https://prove2.me/theorems/8e25edf5-ff4b-5bbf-b139-9dfe8569d7af
-- title:
--   Tprod Mem Nn Real Set
-- statement:
--   Definitions and structural lemmas for Tprod Mem Nn Real Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/TprodMemNnRealSet.lean

import Definitions.hex_a1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SWMeasCAll
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.Densx
open NumberField IsDedekindDomain Topology Filter
def nnRealSet : Set ℂ := {z | z.im = 0 ∧ 0 ≤ z.re}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end PositivityTheory.SiegelWeilFormula.Densx
end


