-- Prove2me | solution 1 for GlobalTheory.PDivGroup.frobTwistBaseChange_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:14:26.86589+00:00
-- url     : https://prove2.me/submissions/9e80b21f-d848-4b61-a920-2d9aa7991637

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv CategoryTheory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] (h : (p : R) = 0)
  (G : PDivGroup p R) {H K : PDivGroup p R}
variable {G}
variable (h' : (p : S) = 0) [Algebra R S] (G)
namespace GlobalTheory.PDivGroup
theorem _root_.solution (n : ℕ) (x : (frobTwist h G).A n) :
    (frobTwistBaseChange h G h').hom.app n (((frobTwist h G).toBase S).app n x) =
      ((G.toBase S).frobTwist h h').app n x :=
  (SemiHom.lift_app _ n 1 x).trans (one_smul _ _)
end GlobalTheory.PDivGroup
