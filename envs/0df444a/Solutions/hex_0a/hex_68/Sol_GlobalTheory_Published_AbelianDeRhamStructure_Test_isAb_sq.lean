-- Prove2me | solution 1 for GlobalTheory.Published.AbelianDeRhamStructure.Test.isAb_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:13:56.216853+00:00
-- url     : https://prove2.me/submissions/e088d0f9-b7b1-4e75-9e1e-4b34a28c3b9d

import Mathlib
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_9c.hex_95.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CommAlgFunctorCohomologyTwoEqZeroOfIsInitial_3b80a6c8b94db137
import Definitions.hex_91.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__OfAbelianDeRham_424001a037b52c35
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.AbelianDeRhamStructure GlobalTheory.Published.AbelianDeRhamStructure.Test
variable {R : Type} [CommRing R]
namespace GlobalTheory.Published.AbelianDeRhamStructure.Test
theorem _root_.solution {A : Over (Sp R)} [GrpObj A] (hA : IsAbelianScheme A) : IsAbelianScheme (A ⊗ A) := by
  have := hA.comm
  have := hA.smooth
  have := hA.proper
  have := hA.geomConnected
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [Over.tensorObj_hom, Limits.pullback.condition]
    infer_instance
  · rw [Over.tensorObj_hom, Limits.pullback.condition]
    infer_instance
  · rw [Over.tensorObj_hom, Limits.pullback.condition]
    exact GeometricallyConnected.comp _ _
end GlobalTheory.Published.AbelianDeRhamStructure.Test
