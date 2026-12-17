-- Prove2me | solution 1 for GlobalTheory.T.extend_generic_point_morphism_of_stalks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:07.516665+00:00
-- url     : https://prove2.me/submissions/284f3bd3-e0ba-4c52-a3ea-7c0f79265b83

import Mathlib
import Definitions.hex_98.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendGenericPointMorphismOfStalks
import Mathlib
import Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_9a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendGenericPointMorphismOfStalksStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_e0.Thm_GlobalTheory_ShFam_GalCarry_Corr_exists_hom_of_extends
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry GlobalTheory.ShFam.GalCarry.Corr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (Y Y' : Var F) (p' : Sp Y.Fn ⟶ Y'.X), p' ≫ Y'.str = genericPt Y ≫ Y.str →
    (∀ y : Y.X, ∃ l : Sp (Y.X.presheaf.stalk y) ⟶ Y'.X, spMap (algebraMap (Y.X.presheaf.stalk y) Y.Fn) ≫ l = p') →
      ∃ φ : Y.X ⟶ Y'.X, genericPt Y ≫ φ = p' ∧ φ ≫ Y'.str = Y.str := by
  first | exact @GlobalTheory.ShFam.GalCarry.Corr.exists_hom_of_extends | exact GlobalTheory.ShFam.GalCarry.Corr.exists_hom_of_extends | (intros; apply GlobalTheory.ShFam.GalCarry.Corr.exists_hom_of_extends <;> assumption)
end _root_.GlobalTheory.T
