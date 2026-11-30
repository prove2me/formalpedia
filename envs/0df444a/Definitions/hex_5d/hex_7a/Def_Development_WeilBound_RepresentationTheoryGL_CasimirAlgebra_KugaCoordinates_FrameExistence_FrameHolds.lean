-- Prove2me | Definitions.hex_5d.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:27:08.042975+00:00
-- url     : https://prove2.me/theorems/5d7a0180-971a-5f00-8981-3fd894cc4e5f
-- title:
--   Frame Holds
-- statement:
--   Definitions and structural lemmas for Frame Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/FrameExistence/FrameHolds.lean

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
namespace PositivityTheory.Rg.Cz.J
open PositivityTheory.Rg.Cz
section
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def c0 : ℂ := (1 + Complex.I) / 2
def ip (X Y : Matrix (Fin a) (Fin a) (Cinf E)) : ℝ := ∑ v, ((X * Y).trace v).re
def cst (i j k : InfinitePlace E × Fin a × Fin a) : ℝ :=
  ip (-iM ((fr i).1 * (fr j).1 - (fr j).1 * (fr i).1)) (fr k).1
end
end PositivityTheory.Rg.Cz.J


