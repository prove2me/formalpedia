-- Prove2me | solution 1 for GlobalTheory.T.local_pair_value_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:43:33.892557+00:00
-- url     : https://prove2.me/submissions/31facb7f-bbbf-40a9-8c27-21cba3148802

import Mathlib
import Definitions.hex_dd.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairValueLinear
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_da.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalPairValueLinearStatement
import Theorems.hex_5a.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Num_locPair_val_linear
import Theorems.hex_9e.hex_b1.Thm_UpperTheory_Reformulated_B_Qp9_locPair_val_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (σ : Type) [Fintype σ] (T : LocPair ι O σ) (P : Ideal (MRing ι O)), (∀ Gs Hs, T.val P (Gs + Hs) = T.val P Gs + T.val P Hs) ∧ (∀ (c : ℝ) Gs, T.val P (fun i => C c * Gs i) = c * T.val P Gs) ∧ ∀ (α : Type) (s : Finset α) (Gs : α → σ → MvPolynomial (σ ⊕ σ) ℝ), T.val P (fun i => ∑ a ∈ s, Gs a i) = ∑ a ∈ s, T.val P (Gs a) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.locPair_val_linear | exact GlobalTheory.CompanionTheory.Ar.Num.locPair_val_linear | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.locPair_val_linear <;> assumption)
end _root_.GlobalTheory.T
