-- Prove2me | solution 1 for GlobalTheory.FrameLift.tan_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:29:04.595171+00:00
-- url     : https://prove2.me/submissions/0f0199dd-04c5-42d0-86d3-9a319a881f69

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_0c.hex_d8.Thm_GlobalTheory_FrameLift_one_push
import Theorems.hex_16.hex_27.Thm_GlobalTheory_FrameLift_fst_alg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l l₂ : Level H}
  {Xo : Moduli Dw l} {Xo₂ : Moduli Dw l₂} {r : Xo₂.X ⟶ Xo.X} (m : SABMap Xo₂.univ.t Xo.univ.t r)
  {S : Type} [CommRing S] {x₂ : Sp S ⟶ Xo₂.X} {x : Sp S ⟶ Xo.X}
namespace GlobalTheory.FrameLift
theorem _root_.solution (e : x₂ ≫ r = x) {v : Sp (DualNumber S) ⟶ Xo₂.univ.t.G.left}
    (hv : v ≫ Xo₂.univ.t.G.hom = spMap (algebraMap S (DualNumber S)) ≫ x₂) :
    IsTanAt x₂ v ↔ IsTanAt x (v ≫ m.φ) := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, ?_⟩
    · rw [Category.assoc, m.cart.1.w, ← Category.assoc, hv, Category.assoc, e]
    · rw [← Category.assoc, h, one_push m.cart e]
  · rintro ⟨-, h⟩
    refine ⟨hv, m.cart.1.hom_ext ?_ ?_⟩
    · rw [Category.assoc, h, one_push m.cart e]
    · rw [Category.assoc, hv, ← Category.assoc, fst_alg, Category.id_comp]
      exact (Over.w (1 : Over.mk x₂ ⟶ Xo₂.univ.t.G)).symm
end GlobalTheory.FrameLift
