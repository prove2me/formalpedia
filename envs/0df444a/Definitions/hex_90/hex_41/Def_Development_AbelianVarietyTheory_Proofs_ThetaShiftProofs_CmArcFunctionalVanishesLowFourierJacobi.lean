-- Prove2me | Definitions.hex_90.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcFunctionalVanishesLowFourierJacobi
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmArcFunctionalVanishesLowFourierJacobi
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:36:36.965203+00:00
-- url     : https://prove2.me/theorems/90418018-ea0a-5ca7-99be-37e080083d74
-- title:
--   Cm Arc Functional Vanishes Low Fourier Jacobi
-- statement:
--   Definitions and structural lemmas for Cm Arc Functional Vanishes Low Fourier Jacobi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CmArcFunctionalVanishesLowFourierJacobi.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_7a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDatumSectionValueCoeffEqFourierJacobiStatement
import Definitions.hex_33.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_TraceFormIndependence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
namespace GlobalTheory.ArcKill
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
end GlobalTheory.ArcKill


