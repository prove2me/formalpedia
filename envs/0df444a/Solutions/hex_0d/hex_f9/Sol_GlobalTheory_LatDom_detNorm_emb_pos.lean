-- Prove2me | solution 1 for GlobalTheory.LatDom.detNorm_emb_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:59:29.661662+00:00
-- url     : https://prove2.me/submissions/2d04e1d7-7b49-4395-a81e-f6d2b053e84d

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_b3.hex_7c.Thm_GlobalTheory_LatDom_detNorm_pos_iff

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
theorem _root_.solution (γ : GL (Fin j) E) : 0 < detNorm E j (emb γ) := by
  rw [detNorm_pos_iff]
  intro w
  rw [of_emb, ← RingHom.map_det]
  exact (map_ne_zero _).2 (Matrix.GeneralLinearGroup.det_ne_zero γ)
end GlobalTheory.LatDom
