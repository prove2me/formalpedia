-- Prove2me | solution 1 for GlobalTheory.PullIntegral.prB_app_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:51:33.279396+00:00
-- url     : https://prove2.me/submissions/87ac8ec2-195c-4209-bb8f-53ceb8d6bf5d

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Theorems.hex_26.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_isDominant_jFR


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PullIntegral
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V]
namespace GlobalTheory.PullIntegral
theorem _root_.solution (D : DegPre V) (F : Type) [Field F] [Algebra (FractionRing V) F] (U : D.P.A.left.Opens) :
    Function.Injective ((DegPre.prB D F).left.app U).hom := by
  have := D.P.isAb.smooth
  have := GC.isDominant_jFR (V := V) F
  have h₁ := IsSchemeTheoreticallyDominant.of_isDominant (DegPre.jFR (R := V) F)
  have hf : Flat D.P.A.hom := inferInstance
  have hq : QuasiCompact (DegPre.jFR (R := V) F) := by
    generalize DegPre.jFR (R := V) F = q
    exact quasiCompact_of_compactSpace q
  have h₂ := IsSchemeTheoreticallyDominant.pullbackSnd (DegPre.jFR (R := V) F) D.P.A.hom
  have h₃ : QuasiCompact (pullback.snd (DegPre.jFR (R := V) F) D.P.A.hom) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback _ _) hq
  exact (pullback.snd (DegPre.jFR (R := V) F) D.P.A.hom).app_injective U
end GlobalTheory.PullIntegral
