-- Prove2me | Definitions.hex_f9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointCarriesFrameFlagsTransferBetweenFlagBundles
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:27:37.973484+00:00
-- url     : https://prove2.me/theorems/f97bad87-7046-5f61-90f7-a614098ea149
-- title:
--   Point Carries Frame Flags Transfer Between Flag Bundles
-- statement:
--   Definitions and structural lemmas for Point Carries Frame Flags Transfer Between Flag Bundles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointCarriesFrameFlagsTransferBetweenFlagBundles.lean

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagBundle.Transfer
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F]
end GlobalTheory.FlagBundle.Transfer
namespace GlobalTheory.FlagBundle
open Transfer
end GlobalTheory.FlagBundle


