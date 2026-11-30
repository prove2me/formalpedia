-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RightRule.path_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:29:21.407765+00:00
-- url     : https://prove2.me/submissions/167ff477-dc2c-4c7e-92a0-7ed85ea10325

import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_87.hex_d8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentRightRule
import Theorems.hex_18.hex_54.Thm_GlobalTheory_CompanionTheory_RightRule_step_ok

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RightRule
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RightRule
theorem _root_.solution {ε : Fin n → Bool} : ∀ (ss : List (Fin n)) (X : GMod n)
    (c : X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (χ : Fin n → ℂ) (js : List (Fin n)),
    RightOK ε X c → RightOK ε (path X χ ss) (pathCoef X c χ ss js)
  | [], _, _, _, _, h => h
  | s :: ss, X, c, χ, js, h => solution ss (step X (χ s)) (stepCoef X (χ s) c (js.headD s)) (χ + Pi.single s 1) js.tail
      (step_ok h _ _)
end GlobalTheory.CompanionTheory.RightRule
