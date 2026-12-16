-- Prove2me | solution 1 for GlobalTheory.T.cm_skew_ideal_fractional_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:10:47.093626+00:00
-- url     : https://prove2.me/submissions/42351659-a830-42bf-aa90-0799915660ed

import Mathlib
import Definitions.hex_37.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmSkewIdealFractionalIdeal
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmSkewIdealFractionalIdealStatement
import Theorems.hex_b0.hex_66.Thm_GlobalTheory_AntiInvFrac_fracId_of_antiInv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (M : Submodule (OF E) E) (ξ : E), ξ ≠ 0 → bar ξ = -ξ →
    (∀ m ∈ M, bar m = -m) → IsUnit M → ∃ 𝔠 : FracId (FR E), ∀ a : FR E, a ∈ 𝔠.elt ↔ (a : E) * ξ ∈ M := by
  first | exact @GlobalTheory.AntiInvFrac.fracId_of_antiInv | exact GlobalTheory.AntiInvFrac.fracId_of_antiInv | (intros; apply GlobalTheory.AntiInvFrac.fracId_of_antiInv <;> assumption)
end _root_.GlobalTheory.T
