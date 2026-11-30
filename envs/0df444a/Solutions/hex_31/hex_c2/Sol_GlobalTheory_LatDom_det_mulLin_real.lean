-- Prove2me | solution 1 for GlobalTheory.LatDom.det_mulLin_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:23:00.090238+00:00
-- url     : https://prove2.me/submissions/78f75b82-d882-4a3f-8ac7-d44b40e5c6a1

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_ea.hex_91.Thm_GlobalTheory_LatDom_det_mulLin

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
theorem _root_.solution (γ : MatInf E j) :
    LinearMap.det ((mulLin γ).restrictScalars ℝ) = detNorm E j γ ^ j := by
  rw [LinearMap.det_restrictScalars, det_mulLin, Algebra.norm_complex_apply, map_pow, Complex.normSq_eq_norm_sq,
    norm_prod, ← Finset.prod_pow]
  rfl
end GlobalTheory.LatDom
