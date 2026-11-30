-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.divCycle_support_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:06:10.19601+00:00
-- url     : https://prove2.me/submissions/15a07bb7-d81a-4aee-89bd-57092fc4fe58

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_ff.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleListPermInvariantStatement
import Definitions.hex_e1.hex_49.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivisorCycleListAdditiveStatement
import Definitions.hex_f1.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HomogeneousClassSubstitutionStatement
import Definitions.hex_d2.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivisorCycleSubstitution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι O)) (f : MRing ι O) : (Function.support (divCycle P f)).Finite := by
  haveI : IsNoetherianRing (MRing ι O) := by
    unfold MRing
    infer_instance
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing (MRing ι O) (P ⊔ Ideal.span {f})).subset ?_
  intro W hW
  by_contra hn
  apply hW
  unfold divCycle
  rw [dif_neg]
  exact fun h => hn h.1
end GlobalTheory.CompanionTheory.Ar.Num
