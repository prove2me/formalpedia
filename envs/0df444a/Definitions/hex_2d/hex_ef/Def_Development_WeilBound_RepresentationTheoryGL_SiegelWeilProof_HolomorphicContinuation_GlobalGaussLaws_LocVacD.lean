-- Prove2me | Definitions.hex_2d.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacD
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacD
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T18:51:03.630257+00:00
-- url     : https://prove2.me/theorems/2def41af-9aaf-5dff-bfbe-6c584b794490
-- title:
--   Loc Vac D
-- statement:
--   Definitions and structural lemmas for Loc Vac D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacD.lean

import Definitions.hex_4c.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ComplexConjugate
namespace PositivityTheory.Rg.Sw.Glob.Vac
variable {m n : ℕ}
def sR (ε : Fin m → Bool) (a : Fin m) : ℝ := if ε a then 1 else -1
end PositivityTheory.Rg.Sw.Glob.Vac


