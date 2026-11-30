-- Prove2me | Definitions.hex_ec.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdConstMul
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdConstMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:00:54.630421+00:00
-- url     : https://prove2.me/theorems/ecb08a86-95c0-52ce-98cb-eea66e390eb6
-- title:
--   Sum Prod Const Mul
-- statement:
--   Definitions and structural lemmas for Sum Prod Const Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SumProdConstMul.lean

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Definitions.hex_ec.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ColValueMulOfDisjointColumns
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan
import Definitions.hex_a4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsEigenColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS FB ev Dof)
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DepthBound
end GlobalTheory.DepthBound


