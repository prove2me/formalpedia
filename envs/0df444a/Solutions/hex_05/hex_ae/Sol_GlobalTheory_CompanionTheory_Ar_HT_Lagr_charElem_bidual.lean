-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.Lagr.charElem_bidual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:50:52.916171+00:00
-- url     : https://prove2.me/submissions/9c6692bd-163b-40d5-a45c-9288064e7fb0

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvdMulOfGroupLikeVal
import Definitions.hex_64.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TateMapDualHomBidual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDivGroup WithConv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.Lagr
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.HT.Lagr
theorem _root_.solution (G : PDivGroup p O) (t : G.Tate) (n : ℕ) :
    charElem (G := G.dual) (tateMap G G.dual.dual O G.bidual.hom t) n =
      toConv (t.pt n).toLinearMap :=
  (charHom_app_muT _ n).symm.trans (dualChar_app_muT t n)
end GlobalTheory.CompanionTheory.Ar.HT.Lagr
