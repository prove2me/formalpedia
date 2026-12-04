-- Prove2me | solution 1 for PositivityTheory.ThKW.RealC.compAt_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:39.489097+00:00
-- url     : https://prove2.me/submissions/cb47affc-6809-42df-9649-607cba5f7b7a

import Mathlib
import Definitions.hex_ee.hex_49.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsBis
import Definitions.hex_0c.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousTheta
import Theorems.hex_37.hex_d5.Thm_GlobalTheory_WeilPartsF_mtF_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.RealC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.ThKW.RealC
theorem _root_.solution {σ : E →ₐ[F] E} (θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (g : GAF σ J) (w : InfinitePlace F) :
    compAtF θ w (mtF σ J g) * compAtF θ w (mtF σ J g⁻¹) = 1 := by
  have : mtF σ J 1 = 1 := by unfold mtF; rw [map_one]; rfl
  unfold compAtF
  rw [← Matrix.map_mul, ← GlobalTheory.WeilPartsF.mtF_mul, mul_inv_cancel, this, Matrix.map_one _ (map_zero _) (map_one _)]
end PositivityTheory.ThKW.RealC
