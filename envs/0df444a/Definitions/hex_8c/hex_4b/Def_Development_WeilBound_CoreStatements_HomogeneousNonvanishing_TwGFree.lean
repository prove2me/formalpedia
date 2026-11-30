-- Prove2me | Definitions.hex_8c.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:09:56.927588+00:00
-- url     : https://prove2.me/theorems/8c4b5789-50d1-4f42-9a30-52f7970bbd99
-- title:
--   Tw GFree
-- statement:
--   Definitions and structural lemmas for Tw GFree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGFree.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
namespace PositivityTheory.UnitarySelfGeneration
attribute [local instance] Algebra.TensorProduct.rightAlgebra
end PositivityTheory.UnitarySelfGeneration


