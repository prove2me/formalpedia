-- Prove2me | Definitions.hex_c3.hex_98.Def_Formalism_PeriodIntegrals_WhitFunctDual
-- name    : Formalism_PeriodIntegrals_WhitFunctDual
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T20:48:33.637806+00:00
-- url     : https://prove2.me/theorems/c398d1d7-87dd-49fb-b8ed-0146e756d5aa
-- title:
--   Whit Funct Dual
-- statement:
--   Definitions and structural lemmas for Whit Funct Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/WhitFunctDual.lean

import Mathlib
import Definitions.hex_7e.hex_ab.Def_Formalism_PadicSubsetSums_CentralIdempotents_EigenbasisOfDistinctRoots
import Definitions.hex_b2.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI
def WhitFunctDual : Prop :=
  Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.GelfandGraevMultOne → Formalism.L2.SG.GGMirabolic.GelfandGraevMultOne
end PI


