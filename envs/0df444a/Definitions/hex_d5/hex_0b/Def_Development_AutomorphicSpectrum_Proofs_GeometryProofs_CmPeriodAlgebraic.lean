-- Prove2me | Definitions.hex_d5.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPeriodAlgebraic
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPeriodAlgebraic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:07:44.434047+00:00
-- url     : https://prove2.me/theorems/d50b41c1-3175-5c7e-bd7e-093027dec3b5
-- title:
--   Cm Period Algebraic
-- statement:
--   Definitions and structural lemmas for Cm Period Algebraic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPeriodAlgebraic.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_f2.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FamilyPurePeriodsSpanStatement
import Definitions.hex_7a.hex_27.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodsSpanPureDecompositionStatement
import Definitions.hex_f3.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGoodReductionModelCmPeriodFibre
import Definitions.hex_05.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmExistsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CM.PeriodModel GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Fl.CMGiven
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.CompanionTheory.Ar.Fl.CMGiven
end


