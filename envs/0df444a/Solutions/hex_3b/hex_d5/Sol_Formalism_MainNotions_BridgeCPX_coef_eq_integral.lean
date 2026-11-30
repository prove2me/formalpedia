-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.coef_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:34:31.228493+00:00
-- url     : https://prove2.me/submissions/1d2da937-8250-4996-b018-09155ed1bb2e

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_eb.hex_7f.Thm_Formalism_MainNotions_BridgeCPX_rep_vec
import Theorems.hex_25.hex_38.Thm_Formalism_MainNotions_BridgeCPX_test_ltr
import Theorems.hex_61.hex_6e.Thm_Formalism_MainNotions_BridgeCPX_umat_inv_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
attribute [local instance] msM
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_552
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_554
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_555
variable [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (u w : H)
    {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : IsTest Φ) (g : UJ ε) :
    ⟪u, σ (umat g) (vec ε σ w Φ)⟫_ℂ =
      ∫ y : UJ ε, Φ (sharpL ε (umat g) * umat y) • ⟪u, σ (umat y) w⟫_ℂ ∂(muG ε) := by
  have h1 := rep_vec hσ w hΦ g⁻¹
  rw [inv_inv] at h1
  rw [h1, vec, ← integral_inner (vec_integrable hσ w (test_ltr hΦ _))]
  congr 1
  funext y
  rw [inner_smul_right, umat_inv_eq]
  rfl
end Formalism.MainNotions.BridgeCPX
