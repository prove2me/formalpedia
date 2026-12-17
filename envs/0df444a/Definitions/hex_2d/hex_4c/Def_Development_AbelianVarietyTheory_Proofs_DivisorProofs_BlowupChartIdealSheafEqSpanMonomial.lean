-- Prove2me | Definitions.hex_2d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlowupChartIdealSheafEqSpanMonomial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlowupChartIdealSheafEqSpanMonomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:29:01.859769+00:00
-- url     : https://prove2.me/theorems/2d4c15dd-610d-5294-a735-2e08c73a4e8b
-- title:
--   Blowup Chart Ideal Sheaf Eq Span Monomial
-- statement:
--   Definitions and structural lemmas for Blowup Chart Ideal Sheaf Eq Span Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlowupChartIdealSheafEqSpanMonomial.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongComapEq
import Definitions.hex_5f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfForallCompleteDvrDominating
import Definitions.hex_26.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinePolarisedMonomialPeriodsMonomialDataStatement
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_6e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafAlongLocalSpecNormalisedBlowupPrincipaStatement
import Definitions.hex_d5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitPeriodFormValuationSumRefinedChartStatement
import Definitions.hex_8c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafAlongLocalSpecMonomialOfConeCombinatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SgZero
end GlobalTheory.SgZero


