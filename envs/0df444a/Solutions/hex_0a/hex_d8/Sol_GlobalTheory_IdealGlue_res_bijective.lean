-- Prove2me | solution 1 for GlobalTheory.IdealGlue.res_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:34.567937+00:00
-- url     : https://prove2.me/submissions/2e0b0699-4aee-43ad-85d3-8b52cee181d8

import Mathlib
import Definitions.hex_3d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafGlueOfOpenImmersions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
open GlobalTheory GlobalTheory.IdealGlue
namespace GlobalTheory.IdealGlue
theorem _root_.solution {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) (e : U = V) :
    Function.Bijective (X.presheaf.map (homOfLE h).op).hom := by
  subst e
  have : homOfLE h = 𝟙 U := Subsingleton.elim _ _
  rw [this, op_id, X.presheaf.map_id]
  exact Function.bijective_id
end GlobalTheory.IdealGlue
