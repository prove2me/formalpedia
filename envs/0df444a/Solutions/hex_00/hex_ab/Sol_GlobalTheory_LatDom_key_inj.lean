-- Prove2me | solution 1 for GlobalTheory.LatDom.key_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:25:18.663052+00:00
-- url     : https://prove2.me/submissions/68f507e1-39e9-46d9-8221-68eaec4bef80

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_e5.hex_74.Thm_GlobalTheory_LatDom_eq_of_nrm_dir

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution {x y : MatInf E j} (h : key x = key y) : x = y := by
  have := toLex.injective h
  exact eq_of_nrm_dir (congrArg Prod.fst this) (congrArg Prod.snd this)
end GlobalTheory.LatDom
