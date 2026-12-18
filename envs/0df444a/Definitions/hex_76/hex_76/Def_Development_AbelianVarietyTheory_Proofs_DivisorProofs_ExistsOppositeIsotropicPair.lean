-- Prove2me | Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeIsotropicPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOppositeIsotropicPair
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:54:45.477847+00:00
-- url     : https://prove2.me/theorems/767689a6-e262-5d39-a4d6-5ddccd274da7
-- title:
--   Exists Opposite Isotropic Pair
-- statement:
--   Definitions and structural lemmas for Exists Opposite Isotropic Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOppositeIsotropicPair.lean

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
namespace GlobalTheory.LowFilt.Opp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Z : Submodule (𝓞 E) D.La}
end GlobalTheory.LowFilt.Opp


