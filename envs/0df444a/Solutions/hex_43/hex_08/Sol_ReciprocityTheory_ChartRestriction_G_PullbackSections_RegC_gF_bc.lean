-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC.gF_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:00:21.530194+00:00
-- url     : https://prove2.me/submissions/f164ca53-492f-4a1e-ad58-637bf1aec2e9

import Definitions.hex_f2.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamEqZero
import Definitions.hex_39.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsFamRep
import Definitions.hex_8c.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RepsXSt
import Definitions.hex_7d.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_RegUnifC
import Theorems.hex_58.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_RegC_bcA_fst
import Theorems.hex_d9.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_DVR_UUA_gF_gs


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
open IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable {D : DegData V (maximalIdeal V)} (F : Type) [Field F] [Algebra (FractionRing V) F]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
theorem _root_.solution (c : FractionRing V) (y : (DegPre.BF D.toPre F).left) :
    gs (bcA F D.toPre).left y ⊤ (gF D.toPre (FractionRing V) c) =
      gs (𝟙 _) y ⊤ (gF D.toPre F (algebraMap (FractionRing V) F c)) := by
  rw [gF_gs, gF, RingHom.comp_apply]
  refine (gs_pull _ _ y ⊤ trivial _).trans ?_
  rw [← Over.comp_left, bcA_fst, Over.comp_left]
  refine (gs_pull _ _ y ⊤ trivial _).symm.trans ?_
  congr 1
  have := congrArg (fun f => f.hom c) (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap (FractionRing V) F)))
  exact this.symm
end ReciprocityTheory.ChartRestriction.G.PullbackSections.RegC
