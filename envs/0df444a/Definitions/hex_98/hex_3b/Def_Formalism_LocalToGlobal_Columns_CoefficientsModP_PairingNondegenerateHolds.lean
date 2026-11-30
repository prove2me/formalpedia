-- Prove2me | Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
-- name    : Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:00:45.444746+00:00
-- url     : https://prove2.me/theorems/983b9868-2c9a-44d4-8175-f7b76215f4dd
-- title:
--   Pairing Nondegenerate Holds
-- statement:
--   Definitions and structural lemmas for Pairing Nondegenerate Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/PairingNondegenerateHolds.lean

import Definitions.hex_fa.hex_84.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkMapInitMinor
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
end Formalism.L2.DIV


