-- Prove2me | solution 1 for UpperTheory.P2.mvd_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T03:49:08.559297+00:00
-- url     : https://prove2.me/submissions/eca4910c-96f8-4385-86da-f74ee06a942a

import Definitions.hex_29.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingExistsUniqueAdditiveExact
import Definitions.hex_7f.hex_44.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MayerVietorisConnectingCupPullback
import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_b3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupProductGradedCommStatement
import Definitions.hex_63.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCupUnitAndPrimitiveRootClassesStatement
import Definitions.hex_13.hex_06.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
open UpperTheory UpperTheory.P2
variable {q : ℕ} [NeZero q]
namespace UpperTheory.P2
theorem _root_.solution {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E) {n n' i i' : ℤ} (hn : n = n') (hi : i = i') (hn1 : n + 1 = n' + 1)
    {c : Ht q (pullback f g) n i} {x : Ht q E (n + 1) i} (h : IsMVd f g (tw q i) n c x) :
    IsMVd f g (tw q i') n' (c.cast hn hi) (x.cast hn1 hi) := by
  subst hn hi; exact h
end UpperTheory.P2
