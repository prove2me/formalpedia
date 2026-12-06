-- Prove2me | solution 1 for GlobalTheory.BSP.polyDelta_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:24:17.062376+00:00
-- url     : https://prove2.me/submissions/d5d0bc7a-5eb8-4cee-b225-104c51438312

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
theorem _root_.solution (D : Delta l A) (i : ℕ) :
    (polyDelta D).δ (MvPolynomial.X i) = MvPolynomial.X (i + 1) :=
  congrArg W2.snd (MvPolynomial.eval₂Hom_X' _ _ i)
end GlobalTheory.BSP
