-- Prove2me | Definitions.hex_e9.hex_c9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_PerfectField
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_PerfectField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:21:27.513534+00:00
-- url     : https://prove2.me/theorems/e9c9a2d6-70c5-56cd-91d9-26b1b11c2a2b
-- title:
--   Perfect Field
-- statement:
--   Definitions and structural lemmas for Perfect Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/PerfectField.lean

import Mathlib
import Definitions.hex_65.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechRepresentativeChernClassTangentValueStatement
import Definitions.hex_4e.hex_40.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_EqOneOfIsRep
import Definitions.hex_d9.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_FinrankOfRankAtStalk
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
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
namespace CrystallinePoints.Pd
end CrystallinePoints.Pd


