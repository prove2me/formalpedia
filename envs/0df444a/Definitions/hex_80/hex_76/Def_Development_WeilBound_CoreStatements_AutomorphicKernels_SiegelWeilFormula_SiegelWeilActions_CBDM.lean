-- Prove2me | Definitions.hex_80.hex_76.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CBDM
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CBDM
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:25:37.260738+00:00
-- url     : https://prove2.me/theorems/8076b4a7-5954-5eeb-b41a-3546ede8721a
-- title:
--   CBDM
-- statement:
--   Definitions and structural lemmas for CBDM, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/CBDM.lean

import Definitions.hex_9f.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CBUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace PositivityTheory.SiegelWeilFormula.Act.CL
section Alg
variable {R : Type} [CommRing R] {n k : ℕ} {i₀ : Fin n} {em : Fin k → Fin n}
end Alg
end PositivityTheory.SiegelWeilFormula.Act.CL
end


