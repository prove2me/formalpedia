-- Prove2me | Definitions.hex_1d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnPolynomialLocalDepthEqPlaceDepth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnPolynomialLocalDepthEqPlaceDepth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:33:28.358483+00:00
-- url     : https://prove2.me/theorems/1d6ad0a8-d9ae-503c-903e-fb03a9e25623
-- title:
--   Column Polynomial Local Depth Eq Place Depth
-- statement:
--   Definitions and structural lemmas for Column Polynomial Local Depth Eq Place Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnPolynomialLocalDepthEqPlaceDepth.lean

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGermOnColumnsSameValueStatement
import Definitions.hex_8f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGermOnCopiesSameValueStatement
import Definitions.hex_50.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFactorDepthEqSumFactorDepthsStatement
import Definitions.hex_7b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDepthOverDvrEqOverClosedFieldStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ColDepth
open GlobalTheory.FGDepth
section Ultra
variable {C : Type} [Field C] (v : AddValuation C (WithTop ℝ))
end Ultra
end GlobalTheory.ColDepth


