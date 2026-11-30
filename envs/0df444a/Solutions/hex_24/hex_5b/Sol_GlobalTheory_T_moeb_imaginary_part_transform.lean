-- Prove2me | solution 1 for GlobalTheory.T.moeb_imaginary_part_transform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:38:18.572934+00:00
-- url     : https://prove2.me/submissions/2df2825e-0252-40c7-9a19-81f066f54c96

import Mathlib
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransform
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Theorems.hex_de.hex_0d.Thm_GlobalTheory_SiegelMoeb_im_moeb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (γ : Sp g) (T : Matrix (Fin g) (Fin g) ℂ), T.IsSymm → IsUnit (den γ T) → (moeb γ T).map (fun t => (t.im : ℂ)) = ((den γ T)⁻¹)ᴴ * T.map (fun t => (t.im : ℂ)) * (den γ T)⁻¹ := by
  first | exact @GlobalTheory.SiegelMoeb.im_moeb | exact GlobalTheory.SiegelMoeb.im_moeb | (intros; apply GlobalTheory.SiegelMoeb.im_moeb <;> assumption)
end _root_.GlobalTheory.T
