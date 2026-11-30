-- Prove2me | Definitions.hex_f9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersLeadingMinorsGeHodgeTate
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCharactersLeadingMinorsGeHodgeTate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:01:13.654054+00:00
-- url     : https://prove2.me/theorems/f9d9403a-fb34-5d75-8b6e-bffd5771c7d7
-- title:
--   Exists Characters Leading Minors Ge Hodge Tate
-- statement:
--   Definitions and structural lemmas for Exists Characters Leading Minors Ge Hodge Tate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCharactersLeadingMinorsGeHodgeTate.lean

import Mathlib
import Definitions.hex_2a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLeadingMinorsGeOfLeRank
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CharDepth
end GlobalTheory.CharDepth


