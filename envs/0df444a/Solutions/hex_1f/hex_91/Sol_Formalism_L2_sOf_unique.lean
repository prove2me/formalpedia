-- Prove2me | solution 1 for Formalism.L2.sOf_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:39:10.739795+00:00
-- url     : https://prove2.me/submissions/ddd31f21-e57b-4bbd-a934-a1a89a934d5b

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_45.hex_cc.Thm_Formalism_L2_sOf_spec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution (D : D7) (i : D.nd.Loc) (s : D.what₂.O →+* D.nd.O i)
    (hs : ∀ y, algebraMap (D.nd.O i) (FractionRing (D.nd.O i)) (s y) = D.nd.embK i (D.what₂.OtoLL y)) :
    s = sOf D i := RingHom.ext fun y => IsFractionRing.injective (D.nd.O i) (FractionRing (D.nd.O i))
    ((hs y).trans (sOf_spec D i y).symm)
end Formalism.L2
