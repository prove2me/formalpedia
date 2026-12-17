-- Prove2me | Definitions.hex_a3.hex_89.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_PolySmulOfSameSing
-- name    : Development_WeilBound_CoreStatements_MultihomogeneousSquares_PolySmulOfSameSing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:36:01.924055+00:00
-- url     : https://prove2.me/theorems/a389c8e2-23ee-53ad-9d17-793899adc68f
-- title:
--   Poly Smul Of Same Sing
-- statement:
--   Definitions and structural lemmas for Poly Smul Of Same Sing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/PolySmulOfSameSing.lean

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_45.hex_36.Def_Development_WeilBound_CoreStatements_FlagImmersions_AevalEqZeroOfMem
import Definitions.hex_fe.hex_b6.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPullB
import Definitions.hex_f2.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpPairOfInputs
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ImageCptReflOfGenPt
import Definitions.hex_f1.hex_33.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CmpHodgeTied
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaUniformisationComplexAbelianVarietiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SquareStatements
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp RootFieldNumerics.Sq
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
end SquareStatements


