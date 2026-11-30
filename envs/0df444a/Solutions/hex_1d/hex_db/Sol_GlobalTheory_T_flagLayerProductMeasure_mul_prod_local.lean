-- Prove2me | solution 1 for GlobalTheory.T.flagLayerProductMeasure_mul_prod_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:56:42.976134+00:00
-- url     : https://prove2.me/submissions/ec85a6da-e135-4804-9185-70d8f5221869

import Mathlib
import Definitions.hex_10.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLayerProductMeasureMulProdLocal
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_5f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLayerProductMeasureMulProdLocalStatement
import Theorems.hex_4d.hex_3b.Thm_GlobalTheory_FlagMeas_layerProd_mul_prod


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (n f a : ℕ) (j : Fin a → ℕ) (s s₁ : Fin a → ℝ) (loc : ι → Fin a → ℝ), (∀ i, s i ^ f = s₁ i ^ f * ∏ v, loc v i) → layerProd n f j s id = layerProd n f j s₁ id * ∏ v, layerProd n 1 j (loc v) id := by
  first | exact @GlobalTheory.FlagMeas.layerProd_mul_prod | exact GlobalTheory.FlagMeas.layerProd_mul_prod | (intros; apply GlobalTheory.FlagMeas.layerProd_mul_prod <;> assumption)
end _root_.GlobalTheory.T
