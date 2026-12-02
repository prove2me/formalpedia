-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.CosieveSiteLaws.inU_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:05:00.919459+00:00
-- url     : https://prove2.me/submissions/676ec003-2690-4b71-a9c9-535a6801b2bd

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Theorems.hex_fa.hex_5c.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_iff
import Theorems.hex_c0.hex_41.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_pt_G

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.CosieveSiteLaws
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto.CosieveSiteLaws
theorem _root_.solution (q : Z ⟶ Spec (CommRingCat.of K)) (u : Y ⟶ Z) (V : Z.Opens) (T : Thick (smFun Y (u ≫ q))) :
    inU (u ≫ q) (u ⁻¹ᵁ V) T ↔ inU q V ((smS u rfl).G.obj T) := by
  rw [inU_iff, inU_iff, pt_G, Scheme.Hom.comp_preimage]
end CrystallineSemistableComparison.Onto.CosieveSiteLaws
