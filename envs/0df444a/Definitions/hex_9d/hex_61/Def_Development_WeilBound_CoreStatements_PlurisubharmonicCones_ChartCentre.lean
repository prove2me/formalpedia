-- Prove2me | Definitions.hex_9d.hex_61.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ChartCentre
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_ChartCentre
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T14:00:59.690956+00:00
-- url     : https://prove2.me/theorems/9d615a96-685e-5dfc-bce2-a67546ef4cf6
-- title:
--   Chart Centre
-- statement:
--   Definitions and structural lemmas for Chart Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ChartCentre.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_63.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBoundStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_d1.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyExpDerivativeLie
import Definitions.hex_9c.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartHodgeComponentLocalStatement
import Definitions.hex_86.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLogPeriodFamilyStatement
import Definitions.hex_90.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicEndomorphismFamilyStatement
import Definitions.hex_4c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsModuleStructureStatement
import Definitions.hex_59.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartHodgeMapStatement
import Definitions.hex_c5.hex_28.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianFamilyHodgeLatticeStatement
import Definitions.hex_d3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentLabelFrameStatement
import Definitions.hex_1e.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicPointsOfComponentStatement
import Definitions.hex_54.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeBound
import Definitions.hex_ef.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalSchemeCoordsInjectiveStatement
import Definitions.hex_7e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeMiddle
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_0c.hex_13.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPrincipal
import Definitions.hex_28.hex_dc.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSeqCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
namespace LevelTowerAlt.Val
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {Xo : ∀ l : Tor.Level H, Moduli D l} {l : Tor.Level H} {c : Coeff l}
  {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)} {II : IntersectionSystem} {K : Type} [Fintype K]
  {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : CMType H → Type}
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc} {S₀ : Finset ℕ}
end LevelTowerAlt.Val


