-- Prove2me | solution 1 for GlobalTheory.GermSectionCompare.isPrim_iff_isPrimG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:42.029325+00:00
-- url     : https://prove2.me/submissions/6d920bab-a44e-4cd7-ae5e-0c1e2faf7479

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Theorems.hex_87.hex_af.Thm_GlobalTheory_GermSectionCompare_corr_iff_val
import Theorems.hex_74.hex_8a.Thm_GlobalTheory_GermSectionCompare_isGen_primEquiv
import Theorems.hex_47.hex_7f.Thm_GlobalTheory_GermSectionCompare_val_primEquiv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X₀ : Scheme.{0}} (t : SAB H X₀)
namespace GlobalTheory.GermSectionCompare
theorem _root_.solution (w : PrimIso t) : GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames.IsPrim t w ↔ IsPrimG t (primEquiv t w) := by
  refine and_congr (isGen_primEquiv t w).symm ?_
  refine (corr_iff_val t.PP.isLB _ _).trans (Iff.trans ?_ (corr_iff_val t.PP.isLB _ _).symm)
  refine forall_congr' fun y => forall_congr' fun J => forall_congr' fun hJ => ?_
  rw [val_mul hJ, val_pull hJ, val_pull hJ, val_one, val_primEquiv t w _ y hJ]
  exact mul_eq_one_iff_inv_eq
end GlobalTheory.GermSectionCompare
