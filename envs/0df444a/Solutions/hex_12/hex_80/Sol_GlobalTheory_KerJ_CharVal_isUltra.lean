-- Prove2me | solution 1 for GlobalTheory.KerJ.CharVal.isUltra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:02:44.87876+00:00
-- url     : https://prove2.me/submissions/83c2bfc0-1034-4331-9936-6b9eb8856d8c

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_5b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NrmIdNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.CharVal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta NumberField
namespace GlobalTheory.KerJ.CharVal
theorem _root_.solution (p : ℕ) [Fact p.Prime] : IsUltrametricDist ℂ_[p] :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (PadicComplex.isNonarchimedean p)
end GlobalTheory.KerJ.CharVal
