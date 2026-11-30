-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC.formBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:57:04.708782+00:00
-- url     : https://prove2.me/submissions/97dcc958-2eab-4496-bb70-2aca4467387a

import Definitions.hex_f2.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamEqZero
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Definitions.hex_7d.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RegUnifC
import Theorems.hex_19.hex_f5.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_bcA_snd
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.UUA
open ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
variable {R : Type} [CommRing R] [IsDomain R] (F : Type) [Field F] [Algebra (FractionRing R) F]
variable (D : DegPre R)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
theorem _root_.solution (k : ℕ) (α : D.X) :
    FormEq (fun i => (bcA F D).left ≫ DegPre.famφ D (FractionRing R) α i) (DegPre.famε k)
      (DegPre.famφ D F α) (DegPre.famε k) := fun U _ h =>
  Finset.prod_congr rfl fun i _ => by
    dsimp only
    rw [GC.famφ_eq, GC.famφ_eq, ← Category.assoc, ← Over.comp_left, bcA_snd]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
