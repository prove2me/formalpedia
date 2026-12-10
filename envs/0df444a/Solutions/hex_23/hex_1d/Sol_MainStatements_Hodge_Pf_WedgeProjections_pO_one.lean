-- Prove2me | solution 1 for MainStatements.Hodge.Pf.WedgeProjections.pO_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T11:48:47.722547+00:00
-- url     : https://prove2.me/submissions/e933ad86-86f0-4149-a043-4455a87f5abd

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_ae.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianPullbackLattices_CompositeRestrictionPullInjective
import Definitions.hex_7f.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianWedgeProducts_POOne
import Theorems.hex_ce.hex_29.Thm_MainStatements_Hodge_Pf_AXO_HO1_base_eq_zero
import Theorems.hex_be.hex_2d.Thm_MainStatements_Hodge_Pf_AXO_pO_comp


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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
open MainStatements MainStatements.Hodge MainStatements.Hodge.Pf MainStatements.Hodge.Pf.WedgeProjections
variable {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A]
namespace MainStatements.Hodge.Pf.WedgeProjections
theorem _root_.solution {Y : Over (Sp R)} (x : HO1 A.hom) : AXO.pO (1 : Y ⟶ A) x = 0 := by
  rw [Hom.one_def, AXO.pO_comp, AXO.HO1_base_eq_zero (AXO.pO _ x), map_zero]
end MainStatements.Hodge.Pf.WedgeProjections
