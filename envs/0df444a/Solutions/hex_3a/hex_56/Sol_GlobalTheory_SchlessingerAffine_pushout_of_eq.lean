-- Prove2me | solution 1 for GlobalTheory.SchlessingerAffine.pushout_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:51.009123+00:00
-- url     : https://prove2.me/submissions/9ccfabc0-1f7e-4e0e-a813-cb44bcf9500d

import Mathlib
import Definitions.hex_11.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutAppLEOfIsPullbackOfIsAffine
import Definitions.hex_29.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchlessingerFlatFibreProductStatement
import Definitions.hex_d9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutAffineFlatAndPushouts
import Theorems.hex_83.hex_35.Thm_GlobalTheory_AffBaseChange_isPushout_appLE_of_isPullback_of_isAffine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GlobalTheory GlobalTheory.SchlessingerAffine
namespace GlobalTheory.SchlessingerAffine
theorem _root_.solution (X X' S S' : Scheme.{0}) (f : X' ⟶ X) (g : X' ⟶ S') (p : X ⟶ S) (q : S' ⟶ S)
    (h : IsPullback f g p q) [IsAffine S] [IsAffine S'] (W : X.Opens) (hW : IsAffineOpen W)
    (O : X'.Opens) (hO : f ⁻¹ᵁ W = O) :
    IsPushout (p.appLE ⊤ W (fun _ _ => trivial)) q.appTop (f.appLE W O hO.ge)
      (g.appLE ⊤ O (fun _ _ => trivial)) := by
  subst hO
  have := GlobalTheory.AffBaseChange.isPushout_appLE_of_isPullback_of_isAffine X X' S S' f g p q h
    inferInstance inferInstance W hW
  rwa [Scheme.Hom.app_eq_appLE] at this
end GlobalTheory.SchlessingerAffine
