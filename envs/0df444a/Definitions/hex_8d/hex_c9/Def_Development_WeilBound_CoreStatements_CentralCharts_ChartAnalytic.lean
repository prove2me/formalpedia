-- Prove2me | Definitions.hex_8d.hex_c9.Def_Development_WeilBound_CoreStatements_CentralCharts_ChartAnalytic
-- name    : Development_WeilBound_CoreStatements_CentralCharts_ChartAnalytic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T09:50:25.975126+00:00
-- url     : https://prove2.me/theorems/8dc91af9-d767-593c-b059-f93c1c8d2a1d
-- title:
--   Chart Analytic
-- statement:
--   Definitions and structural lemmas for Chart Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ChartAnalytic.lean

import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Definitions.hex_5d.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagWeightedDegreeSection
import Definitions.hex_19.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootLinesFlagDegreeStatement
import Definitions.hex_ef.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GlobalPairSumGramBoundStatement
import Definitions.hex_b6.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixChangeFrameStatement
import Definitions.hex_8b.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameDomainInSegreChartStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {Xo : ∀ l : Tor.Level H, Moduli D l} {l : Tor.Level H} {c : Coeff l} [NumberField c.F]
  {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] [CharZero Ω]
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
end AnalyticReference.An


