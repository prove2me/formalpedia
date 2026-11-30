-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.quad_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:37:55.07949+00:00
-- url     : https://prove2.me/submissions/a280295e-190b-4d97-afee-641fcdeffdc8

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K}
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (hK : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d δ) : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsQuadField K d (-δ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK
  exact ⟨h1, h2, h3, h4, by rw [neg_sq, h5]⟩
end GlobalTheory.NormLevelCompare
