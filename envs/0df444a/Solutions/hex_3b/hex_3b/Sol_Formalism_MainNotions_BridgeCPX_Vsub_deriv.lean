-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.Vsub_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:07.887375+00:00
-- url     : https://prove2.me/submissions/4ded0920-5e8f-42c8-9534-d1b0436aebf5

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
import Theorems.hex_ae.hex_7c.Thm_Formalism_MainNotions_BridgeCPX_test_der
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_BridgeCPX_umat_expG
import Theorems.hex_b0.hex_72.Thm_Formalism_MainNotions_BridgeCPX_hasDerivAt_vec
import Theorems.hex_76.hex_a5.Thm_Formalism_MainNotions_BridgeCPX_inG_neg
import Theorems.hex_6c.hex_e8.Thm_Formalism_MainNotions_BridgeCPX_expG_neg_inv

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
variable [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (w : H)
    {x : H} (hx : x ∈ Vsub ε hσ w) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) :
    ∃ x' ∈ Vsub ε hσ w, HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • X)) x) x' 0 := by
  obtain ⟨Φ, hΦ, rfl⟩ := hx
  refine ⟨vec ε σ w (der (-X) Φ), ⟨_, test_der hΦ _, rfl⟩, ?_⟩
  have h := hasDerivAt_vec hσ w hΦ (inG_neg hX)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show σ (NormedSpace.exp ((t : ℂ) • X)) (vec ε σ w Φ) = vec ε σ w (ltr (NormedSpace.exp ((t : ℂ) • (-X))) Φ)
  rw [← umat_expG (inG_neg hX) t, ← rep_vec hσ w hΦ, expG_neg_inv hX, umat_expG hX]
end Formalism.MainNotions.BridgeCPX
