-- Prove2me | solution 1 for GlobalTheory.BSP.polyDelta_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:24:13.59605+00:00
-- url     : https://prove2.me/submissions/16e625d6-2b95-4a1d-bee7-f6319457088c

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism
open GlobalTheory GlobalTheory.BSP
variable (l : ℕ) {A B : Type} [CommRing A] [CommRing B]
variable {l} [hl : Fact l.Prime]
namespace GlobalTheory.BSP
theorem _root_.solution (D : Delta l A) (a : A) :
    (polyDelta D).δ (MvPolynomial.C a) = MvPolynomial.C (D.δ a) :=
  congrArg W2.snd (MvPolynomial.eval₂Hom_C _ _ a)
end GlobalTheory.BSP
