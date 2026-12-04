-- Prove2me | solution 1 for GlobalTheory.CharValCompare.isFrames_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:21.02662+00:00
-- url     : https://prove2.me/submissions/74c91401-080f-4af2-8c15-5182f4ae3fe0

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]
omit [StarRing E]
namespace GlobalTheory.CharValCompare
theorem _root_.solution {n : ℕ} {SB : Finset (HeightOneSpectrum (𝓞 E))} (N : Submodule (𝓞 E) (Sp E n)) (fr : Frs E n SB) :
    CharacterValuation.IsFrames N fr ↔ ScalarCharacterTwist.FrOf N fr := Iff.rfl
end GlobalTheory.CharValCompare
