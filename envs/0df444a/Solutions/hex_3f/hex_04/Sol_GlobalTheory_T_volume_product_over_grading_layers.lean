-- Prove2me | solution 1 for GlobalTheory.T.volume_product_over_grading_layers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:35.041536+00:00
-- url     : https://prove2.me/submissions/c114ba0d-c4ab-41c2-aeac-4432bc017ba3

import Mathlib
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeProductOverGradingLayers
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_bb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeProductOverGradingLayersStatement
import Theorems.hex_33.hex_f1.Thm_GlobalTheory_LayerBox_volume_layer_box


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (d m : ℕ) (deg : Fin d → ℕ) (D : ∀ c : ℕ, Set (ι → {i : Fin d // deg i = c} → ℝ)), (ι → ∀ i, deg i < m) → (∀ c, MeasurableSet (D c)) → volume {x : ι → Fin d → ℝ | ∀ c < m, (fun v (i : {i : Fin d // deg i = c}) => x v i.1) ∈ D c} = ∏ c ∈ Finset.range m, volume (D c) := by
  first | exact @GlobalTheory.LayerBox.volume_layer_box | exact GlobalTheory.LayerBox.volume_layer_box | (intros; apply GlobalTheory.LayerBox.volume_layer_box <;> assumption)
end _root_.GlobalTheory.T
