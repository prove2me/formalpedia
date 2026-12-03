-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ringHom_extend_of_isIntegral_0ee0a16892d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:30:15.258869+00:00
-- url     : https://prove2.me/submissions/8c477c79-c948-4edd-b529-39419364c0c0

import Mathlib
import Theorems.hex_fa.hex_fe.Thm_P2M_UpperTheory_Reformulated_B_RingHomExtensionOfIntegral_exists_ringHom_extend_of_isIntegral__9d2294342075
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
theorem _root_.solution {R S K : Type*} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K]
    [Algebra R S] [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) (f : R →+* K) :
    ∃ g : S →+* K, ∀ r, g (algebraMap R S r) = f r :=
  _root_.P2M_UpperTheory_Reformulated_B_RingHomExtensionOfIntegral_exists_ringHom_extend_of_isIntegral__9d2294342075 hinj f
end GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift
