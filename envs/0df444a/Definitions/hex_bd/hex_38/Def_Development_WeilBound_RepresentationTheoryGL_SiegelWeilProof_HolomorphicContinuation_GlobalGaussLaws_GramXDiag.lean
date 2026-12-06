-- Prove2me | Definitions.hex_bd.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GramXDiag
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GramXDiag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:02:44.153212+00:00
-- url     : https://prove2.me/theorems/bd384d26-0273-5ac7-8dbe-dddbdbe2c67d
-- title:
--   Gram XDiag
-- statement:
--   Definitions and structural lemmas for Gram XDiag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GramXDiag.lean

import Definitions.hex_b1.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfInG
import Definitions.hex_32.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Complex
namespace PositivityTheory.Rg.Sw.Glob.VacC
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacS
variable {m n : ℕ}
def sigR (ε : Fin m → Bool) (a : Fin m) : ℝ := if ε a then 1 else -1
end PositivityTheory.Rg.Sw.Glob.VacC


