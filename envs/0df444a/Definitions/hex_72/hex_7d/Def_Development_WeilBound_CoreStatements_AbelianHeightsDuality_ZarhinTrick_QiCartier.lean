-- Prove2me | Definitions.hex_72.hex_7d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiCartier
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiCartier
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T22:02:06.021752+00:00
-- url     : https://prove2.me/theorems/727d880a-4bb4-43f6-9424-e03f511222eb
-- title:
--   Qi Cartier
-- statement:
--   Definitions and structural lemmas for Qi Cartier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/ZarhinTrick/QiCartier.lean

import Mathlib
import Definitions.hex_c4.hex_eb.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiCoreDefs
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
open TensorProduct
namespace PositivityTheory.PrwZar.Qi
variable {K H : Type} [Field K] [CommRing H] [Algebra K H]
end PositivityTheory.PrwZar.Qi


