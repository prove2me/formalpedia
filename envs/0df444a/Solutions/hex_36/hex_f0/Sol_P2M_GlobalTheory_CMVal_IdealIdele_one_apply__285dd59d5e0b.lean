-- Prove2me | solution 1 for P2M_GlobalTheory_CMVal_IdealIdele_one_apply__285dd59d5e0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:08:50.88105+00:00
-- url     : https://prove2.me/submissions/4c439a27-bef6-4844-8b5c-455bed30c44c

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_e5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdeals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.IdealIdele
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CMVal.IdealIdele
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) : ((1 : (Af E)ˣ) : Af E) w = 1 := rfl
end GlobalTheory.CMVal.IdealIdele
