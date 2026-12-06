-- Prove2me | solution 2 for GlobalTheory.T.l2SG_phiOf_eq_l2SG_wT_of_goodLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:06:49.740956+00:00
-- url     : https://prove2.me/submissions/2d280b5b-0e45-4fb8-b243-62660e011b24

import Mathlib
import Definitions.hex_1a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselLowestVectorLocalMassEqTransported
import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_47.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselLowestVectorLocalMassEqTransportedStatement
import Theorems.hex_4f.hex_f8.Thm_GlobalTheory_PhiTranslate_bessel_lowest_vector_local_mass_eq_transported


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D) (C : Choice X 1) (hB : WuBessel C), GoodLoc C hB → ∀ (u : D.what₂.Word) (τ : D.what₂.Tau), l2SG (C.nuS u τ) (phiOf hB u τ) = l2SG (C.nuS u τ) (wT C u τ) := by
  first | exact @GlobalTheory.PhiTranslate.bessel_lowest_vector_local_mass_eq_transported | exact GlobalTheory.PhiTranslate.bessel_lowest_vector_local_mass_eq_transported | (intros; apply GlobalTheory.PhiTranslate.bessel_lowest_vector_local_mass_eq_transported <;> assumption)
end _root_.GlobalTheory.T
