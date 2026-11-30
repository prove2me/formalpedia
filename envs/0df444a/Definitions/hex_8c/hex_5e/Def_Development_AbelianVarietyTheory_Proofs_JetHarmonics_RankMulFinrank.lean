-- Prove2me | Definitions.hex_8c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RankMulFinrank
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_RankMulFinrank
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:25:39.985231+00:00
-- url     : https://prove2.me/theorems/8c5eb02c-496b-51ec-8357-ce4f008016ee
-- title:
--   Rank Mul Finrank
-- statement:
--   Definitions and structural lemmas for Rank Mul Finrank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RankMulFinrank.lean

import Mathlib
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_63.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_TensPtsSt
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LieRankSum
end GlobalTheory.LieRankSum


