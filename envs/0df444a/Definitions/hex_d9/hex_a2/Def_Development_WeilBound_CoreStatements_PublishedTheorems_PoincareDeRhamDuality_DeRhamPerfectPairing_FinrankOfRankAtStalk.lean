-- Prove2me | Definitions.hex_d9.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_FinrankOfRankAtStalk
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_FinrankOfRankAtStalk
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T05:57:20.711781+00:00
-- url     : https://prove2.me/theorems/d9a24b77-3a7f-5c0b-93e5-03812539aff8
-- title:
--   Finrank Of Rank At Stalk
-- statement:
--   Definitions and structural lemmas for Finrank Of Rank At Stalk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/FinrankOfRankAtStalk.lean

import Mathlib
import Definitions.hex_f9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernEqSumCupInvariantForms
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace CrystallinePoints.Pd
open GlobalTheory.PolForm
end CrystallinePoints.Pd


