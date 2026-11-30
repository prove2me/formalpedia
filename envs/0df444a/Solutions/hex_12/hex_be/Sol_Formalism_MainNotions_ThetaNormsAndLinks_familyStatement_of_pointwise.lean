-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.familyStatement_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:59:46.605654+00:00
-- url     : https://prove2.me/submissions/83ba45a0-d871-4cc6-9bb6-13b85cf010bf

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution {H : WeightAlgebra.KHyp} {C2h A2 CR CRd : ℝ} (hC : 2 ≤ CRd)
    (h : ∀ (D : D7) (L : SizeData₂ D) (nch : NChoice D) (X : LiftErrorLocal.Loc D nch) (Z : Loc8 X) (CT : ℝ),
      Stmt D L X Z H C2h A2 CR CT CRd) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (CH : ℝ) :
    KudlaFamilyStatement H C2h A2 CR CRd Fm CH := by
  rintro XF ZF ⟨x0, h0⟩
  exact ⟨x0, fun x hx hx0 i => h _ _ _ _ _ _ hC (h0 x hx hx0 i)⟩
end Formalism.MainNotions.ThetaNormsAndLinks
