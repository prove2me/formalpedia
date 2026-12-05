-- Prove2me | solution 1 for PositivityTheory.RgHe.SM.algId
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T14:50:31.570305+00:00
-- url     : https://prove2.me/submissions/16144a7c-4070-4c08-84bd-df5bc41cd0f7

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_79.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowExp
import Definitions.hex_ee.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmColExp
import Definitions.hex_ed.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_RrCompCastSucc
import Theorems.hex_93.hex_4b.Thm_GlobalTheory_CompanionTheory_RgHeSM_algId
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
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM
open Formalism.REAL Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
variable {N : ℕ}
theorem _root_.solution : AlgId := by
  first
  | exact GlobalTheory.CompanionTheory.RgHeSM.algId
  | (intros; exact GlobalTheory.CompanionTheory.RgHeSM.algId)
  | (apply GlobalTheory.CompanionTheory.RgHeSM.algId <;> first | assumption | infer_instance)
