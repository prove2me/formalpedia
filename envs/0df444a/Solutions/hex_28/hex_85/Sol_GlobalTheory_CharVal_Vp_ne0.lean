-- Prove2me | solution 1 for GlobalTheory.CharVal.Vp.ne0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:15:50.741074+00:00
-- url     : https://prove2.me/submissions/39faf3e5-2c69-4383-92a3-8d06fcf35985

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjPConjP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharVal GlobalTheory.CharVal.Vp
variable {E : Type} [Field E] [NumberField E] [StarRing E]
omit [StarRing E]
namespace GlobalTheory.CharVal.Vp
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : (P.asIdeal : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 P.ne_bot
end GlobalTheory.CharVal.Vp
