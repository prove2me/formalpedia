-- Prove2me | solution 1 for GlobalTheory.HilbertSch.transferIso_inv_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:12:59.048149+00:00
-- url     : https://prove2.me/submissions/18855972-4ece-4b7a-8079-b8728bebce5f

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_30.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbertSchemeRepresentableOfIso
import Theorems.hex_35.hex_21.Thm_GlobalTheory_HilbertSch_transferIso_hom_snd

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
open GlobalTheory GlobalTheory.HilbertSch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace GlobalTheory.HilbertSch
theorem _root_.solution {S Z S' Z' : Scheme.{0}} (z : Z ⟶ S) (z' : Z' ⟶ S') (eS : S' ≅ S) (eZ : Z' ≅ Z)
    (hsq : eZ.hom ≫ z = z' ≫ eS.hom) {T : Scheme.{0}} (g' : T ⟶ S') (g : T ⟶ S) (hg : g' ≫ eS.hom = g) :
    (transferIso z z' eS eZ hsq g' g hg).inv ≫ pullback.snd z' g' = pullback.snd z g := by
  rw [Iso.inv_comp_eq, transferIso_hom_snd]
end GlobalTheory.HilbertSch
