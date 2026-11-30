-- Prove2me | solution 1 for GlobalTheory.SchlessingerAffine.nilTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:52.200575+00:00
-- url     : https://prove2.me/submissions/b8345d1b-7c88-46e2-9c84-93a67d967632

import Mathlib
import Definitions.hex_11.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutAppLEOfIsPullbackOfIsAffine
import Definitions.hex_29.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchlessingerFlatFibreProductStatement
import Definitions.hex_d9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutAffineFlatAndPushouts
import Theorems.hex_f2.hex_be.Thm_GlobalTheory_SchlessingerAffine_nilKer
import Theorems.hex_b0.hex_71.Thm_GlobalTheory_SchlessingerAffine_appTop_eq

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
theorem _root_.solution {R S : CommRingCat.{0}} (f : R ⟶ S) (h : IsNilpotent (RingHom.ker f.hom)) :
    IsNilpotent (RingHom.ker (Spec.map f).appTop.hom) := by
  rw [appTop_eq]
  exact nilKer (Scheme.ΓSpecIso R) f (Scheme.ΓSpecIso S).symm h
end GlobalTheory.SchlessingerAffine
