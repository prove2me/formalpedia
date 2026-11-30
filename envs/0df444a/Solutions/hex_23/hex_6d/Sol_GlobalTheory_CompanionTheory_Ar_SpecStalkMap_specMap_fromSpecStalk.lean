-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SpecStalkMap.specMap_fromSpecStalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:51:30.250138+00:00
-- url     : https://prove2.me/submissions/b4ec9064-8460-402f-adbe-e00d110f8048

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_5d.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CodimOneGramTwistAgreeStatement
import Definitions.hex_24.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorIffStatement
import Definitions.hex_7d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqOfEqGenericProjectiveStatement
import Definitions.hex_4d.hex_89.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwPhiF
import Definitions.hex_0a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EventuallyOneTmulAdicIntegralCoords
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_b4.hex_cc.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwistedGramMatricesMatch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SpecStalkMap
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.SpecStalkMap
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (q : X)
    (h : ξ (IsLocalRing.closedPoint (CommRingCat.of Ω)) ⤳ q) :
    Spec.map (X.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo ξ) ≫ X.fromSpecStalk q = ξ := by
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ
end GlobalTheory.CompanionTheory.Ar.SpecStalkMap
