-- Prove2me | Definitions.hex_ed.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_RrCompCastSucc
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_RrCompCastSucc
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:38:19.746923+00:00
-- url     : https://prove2.me/theorems/ed1d4d66-57b8-5ef5-9f51-76e6232b1a64
-- title:
--   Rr Comp Cast Succ
-- statement:
--   Definitions and structural lemmas for Rr Comp Cast Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/WordSpans/RrCompCastSucc.lean

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_79.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowExp
import Definitions.hex_ee.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmColExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
namespace PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
section Ring
variable {A : Type} [Ring A] [Algebra ℂ A]
end Ring
variable {N : ℕ}
def rr (ι : Fin (N + 1) → Fin (N + 2)) (z : Fin (N + 2)) : Fin (N + 2) → Fin (N + 2) :=
  Fin.lastCases (motive := fun _ => Fin (N + 2)) z ι
end PositivityTheory.RgHe.SM


