-- Prove2me | solution 2 for GlobalTheory.T.exists_isLocalLevelAtPrimeOfLevelDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:28.615229+00:00
-- url     : https://prove2.me/submissions/3f5078fe-38e7-4500-914b-cac23864403b

import Mathlib
import Definitions.hex_84.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsLocalLevelAtPrimeOfLevelDatum
import Definitions.hex_38.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRedMap
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_6d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsLocalLevelAtPrimeOfLevelDatumStatement
import Theorems.hex_ad.hex_66.Thm_GlobalTheory_StepVec_exists_isLocLevel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor GlobalTheory.StepVec
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (v : FinPl D) (φ : SplitProj D v) (PP : Formalism.L2.DIV.Pl D.host.E)
    (r : v.adicCompletionIntegers D.host.F →+* Formalism.L2.DIV.kP PP), IsRedMap φ PP r →
    ∀ (a : ℕ) (L : Formalism.L2.DIV.LevDat D.host.E ℂ a) (H : Subgroup (GL (Fin L.r) (Formalism.L2.DIV.kP PP))) (c : H →* ℂˣ),
    ∃ (J : Subgroup (GL (Fin a) (v.adicCompletionIntegers D.host.F))) (lam : J →* ℂˣ), IsLocLevel φ PP L H c J lam := by
  first | exact @GlobalTheory.StepVec.exists_isLocLevel | exact GlobalTheory.StepVec.exists_isLocLevel | (intros; apply GlobalTheory.StepVec.exists_isLocLevel <;> assumption)
end _root_.GlobalTheory.T
