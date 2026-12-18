-- Prove2me | solution 1 for SheetDecomposition.volEq_of_degPush
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T03:08:22.353137+00:00
-- url     : https://prove2.me/submissions/e4deeb12-21c3-479f-9a80-aeac3f62b0a2

import Definitions.hex_f6.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_VolEqOf
import Definitions.hex_1e.hex_29.Def_Development_WeilBound_CoreStatements_VolumeEquality_HolNull
import Definitions.hex_0c.hex_de.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeets
import Definitions.hex_f8.hex_55.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRoots
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Definitions.hex_58.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnif
import Definitions.hex_cc.hex_75.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePiece
import Definitions.hex_bd.hex_74.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVol
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_42.hex_30.Def_Development_WeilBound_CoreStatements_VolumeEquality_VolEqOfDegPush
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_fd.Thm_SheetDecomposition_ballVolEq
import Theorems.hex_16.hex_bc.Thm_SheetDecomposition_baseUnifEx2
import Theorems.hex_14.hex_15.Thm_SheetDecomposition_chartMeets
import Theorems.hex_1a.hex_01.Thm_SheetDecomposition_coverRoots
import Theorems.hex_09.hex_7d.Thm_SheetDecomposition_holNull
import Theorems.hex_b0.hex_b7.Thm_SheetDecomposition_locInj
import Theorems.hex_48.hex_e0.Thm_SheetDecomposition_onePiece
import Theorems.hex_bb.hex_55.Thm_SheetDecomposition_rootBranches
import Theorems.hex_2a.hex_f1.Thm_SheetDecomposition_volEq_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.LowerBoundFree (ComponentData ComponentSetting degMu ArLimExists slX)
namespace SheetDecomposition
theorem _root_.solution (h : SheetDecomposition.DegPush) : GlobalTheory.CompanionTheory.Ar.Cmp.CmpSt → Given → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] (H : Host E) (D : Datum H) (Xo : ∀ l : Level H, Moduli D l) (l : Level H) (c : Coeff l) (Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)) [DecidableEq (CMType H)] (T : RootTower (CMType H) (D.p + D.q)) (o : GoodOrigin Y T) (II : IntersectionSystem), IsGlobal Xo l c Y → o.Extra → IsFullIntersectionSystem II → 1 ≤ D.q → 3 * D.q + 1 ≤ D.p + D.q → T.VolEq :=
  SheetDecomposition.volEq_of SheetDecomposition.holNull SheetDecomposition.chartMeets SheetDecomposition.rootBranches SheetDecomposition.coverRoots SheetDecomposition.locInj SheetDecomposition.baseUnifEx2 SheetDecomposition.onePiece
    SheetDecomposition.ballVolEq h
end SheetDecomposition
