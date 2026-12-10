-- Prove2me | Definitions.hex_ca.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHeightBound
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHeightBound
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T09:49:27.509515+00:00
-- url     : https://prove2.me/theorems/ca639a04-2092-5f99-97b0-b26cf34fe364
-- title:
--   Lie Metric Height Bound
-- statement:
--   Definitions and structural lemmas for Lie Metric Height Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricHeightBound.lean

import Mathlib
import Definitions.hex_52.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbBound
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_3a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartLocalNormalForm
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_89.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalNearBoundaryStatement
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_13.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianBoundConjugateStatement
import Definitions.hex_cd.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodPointOrConjugateStatement
import Definitions.hex_a3.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteGeneratingValuesStatement
import Definitions.hex_a2.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieModelExistsStatement
import Definitions.hex_13.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryChartLieMetricBoundStatement
import Definitions.hex_64.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentHolomorphicCoverStatement
import Definitions.hex_9d.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentFiniteChartsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.QuotUnif
open _root_.Metric
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K]
  {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
end GlobalTheory.CompanionTheory.Ar.QuotUnif


