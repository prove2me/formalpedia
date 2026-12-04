-- Prove2me | solution 1 for GlobalTheory.SemilinTransport.semi_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:12:33.016179+00:00
-- url     : https://prove2.me/submissions/a6e0f1f0-8556-47fd-a6ab-cd4e9f155f86

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SemilinTransport
open MvPolynomial
variable {R : Type} [CommRing R] {ι : Type} (N : ℕ) (mu : ι → ℕ → ℕ)
namespace GlobalTheory.SemilinTransport
theorem _root_.solution (σ : R →+* R) (c : R) (y : NablaT R N mu) :
    semi N mu σ (c • y) = σ c • semi N mu σ y :=
  (PiTensorProduct.lift (mlin N mu σ)).map_smul c y
end GlobalTheory.SemilinTransport
