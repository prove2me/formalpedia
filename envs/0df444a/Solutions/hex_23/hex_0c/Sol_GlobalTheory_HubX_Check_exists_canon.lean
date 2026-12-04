-- Prove2me | solution 1 for GlobalTheory.HubX.Check.exists_canon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:15:37.650235+00:00
-- url     : https://prove2.me/submissions/bb30324e-5999-4a14-ab14-8c87a80623ab

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
import Theorems.hex_36.hex_b6.Thm_GlobalTheory_HubX_canon_ourX
import Theorems.hex_a0.hex_d6.Thm_GlobalTheory_PtCore_PtFam_exists_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}
variable {L : SizeData₂ D} {HW : HWOf D.loc} {R : KillingConditions.RowK} {X : KillingConditions.HubData D}
namespace GlobalTheory.HubX.Check
theorem _root_.solution (L : SizeData₂ D) (HW : HWOf D.loc) (R : KillingConditions.RowK) (I : TwIn D) (exc : Finset ℕ)
    (hC : GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple.Complement_at D) (hr : ∀ i, ∃ r, GoodR D.nd i r) :
    ∃ X, Canon L HW R X ∧ X.I = I ∧ X.exc = exc := by
  obtain ⟨r, ρ, h⟩ := GlobalTheory.PtCore.PtFam.exists_pair hC hr
  exact ⟨_, canon_ourX L HW R r ρ (fun _ _ => 0) exc I h, rfl, rfl⟩
end GlobalTheory.HubX.Check
