-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFinGlue.sep_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:44:08.034217+00:00
-- url     : https://prove2.me/submissions/8383403f-d86e-440b-9793-038b0e5d5287

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_4c.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DualMapSOfIdToRingHom
import Definitions.hex_a0.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlue
import Theorems.hex_da.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_dAway_ext
import Theorems.hex_bf.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_fromL_comp
import Theorems.hex_32.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Chart_fromL_toL
import Theorems.hex_82.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_Chart_toL_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Chart (dAway dAway_ext dAway_lift isUnit_dAway Ld toL fromL toL_comp fromL_comp fromL_toL)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFinGlue
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.LieFinGlue
theorem _root_.solution {X : Scheme.{0}} {J : Type} (f : J → R) (hf : Ideal.span (Set.range f) = ⊤)
    (a b : Sp R ⟶ X)
    (h : ∀ i, spMap (algebraMap R (Localization.Away (f i))) ≫ a =
      spMap (algebraMap R (Localization.Away (f i))) ≫ b) : a = b :=
  Scheme.Cover.hom_ext (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of R) _ hf).openCover _ _
    fun (k : J) => h k
end GlobalTheory.CompanionTheory.Ar.LieFinGlue
