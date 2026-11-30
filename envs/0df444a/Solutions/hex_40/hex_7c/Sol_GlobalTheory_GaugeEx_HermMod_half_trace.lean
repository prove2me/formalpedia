-- Prove2me | solution 1 for GlobalTheory.GaugeEx.HermMod.half_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:49:25.870233+00:00
-- url     : https://prove2.me/submissions/7c59be04-fd4c-4707-966e-bdc458c96dc6

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_28.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNorm
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensor
import Theorems.hex_2b.hex_75.Thm_GlobalTheory_GaugeEx_HermMod_trace_tensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.HermMod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E}
variable (R : Type) [CommRing R] [Algebra F R]
namespace GlobalTheory.GaugeEx.HermMod
theorem _root_.solution (h : IsCMExt F E σ) {z : R ⊗[F] E} (hs : sigR R σ z = z) :
    algebraMap R (R ⊗[F] E) (algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E) z) = z := by
  have h2 : algebraMap R (R ⊗[F] E) (algebraMap F R (1 / 2)) * 2 = 1 := by
    rw [← IsScalarTower.algebraMap_apply, ← map_ofNat (algebraMap F (R ⊗[F] E)) 2, ← map_mul,
      show (1 / 2 * 2 : F) = 1 by norm_num, map_one]
  rw [map_mul, trace_tensor R h, hs, ← two_mul, ← mul_assoc, h2, one_mul]
end GlobalTheory.GaugeEx.HermMod
