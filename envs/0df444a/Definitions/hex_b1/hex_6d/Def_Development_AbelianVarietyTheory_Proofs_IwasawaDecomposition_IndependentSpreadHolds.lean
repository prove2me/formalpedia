-- Prove2me | Definitions.hex_b1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependentSpreadHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependentSpreadHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T19:07:37.517011+00:00
-- url     : https://prove2.me/theorems/b16d203f-0cdf-5760-860e-7de255226a7b
-- title:
--   Independent Spread Holds
-- statement:
--   Definitions and structural lemmas for Independent Spread Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IndependentSpreadHolds.lean

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_41.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependenceFieldExtensionStatement
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndependenceGenericOfSpecialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LN GlobalTheory.TorRef
open scoped CategoryTheory.Obj
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


