-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.test_ltr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:18:22.333461+00:00
-- url     : https://prove2.me/submissions/065abaee-172a-4b92-9470-12067594e097

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ) (g : UJ ε) : IsTest (ltr (umat g) Φ) := by
  constructor
  · exact hΦ.1.comp (lmulL (umat g)).contDiff
  · let e : Matrix (Fin n) (Fin n) ℂ ≃ₜ Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun m => umat g * m
        invFun := fun m => umat g⁻¹ * m
        left_inv := fun m => by
          show umat g⁻¹ * (umat g * m) = m
          rw [← Matrix.mul_assoc]
          have : umat g⁻¹ * umat g = umat (g⁻¹ * g) := rfl
          rw [this, inv_mul_cancel]; exact Matrix.one_mul m
        right_inv := fun m => by
          show umat g * (umat g⁻¹ * m) = m
          rw [← Matrix.mul_assoc]
          have : umat g * umat g⁻¹ = umat (g * g⁻¹) := rfl
          rw [this, mul_inv_cancel]; exact Matrix.one_mul m
        continuous_toFun := (lmulL (umat g)).continuous
        continuous_invFun := (lmulL (umat g⁻¹)).continuous }
    exact hΦ.2.comp_homeomorph e
end Formalism.MainNotions.BridgeCPX
