-- Prove2me | Definitions.hex_f4.hex_0d.Def_Formalism_GelfandTransference_HadamardGelfand_Highest
-- name    : Formalism_GelfandTransference_HadamardGelfand_Highest
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T17:48:24.123754+00:00
-- url     : https://prove2.me/theorems/f40dd82a-7f61-4b6d-90a9-f3687593ba95
-- title:
--   Highest
-- statement:
--   Definitions and structural lemmas for Highest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GelfandTransference/HadamardGelfand/Highest.lean

import Mathlib
import Definitions.hex_6a.hex_19.Def_Formalism_GelfandTransference_Statement
import Definitions.hex_9c.hex_d8.Def_Formalism_GelfandTransference_GelfandCentral
import Definitions.hex_d8.hex_4a.Def_Formalism_GelfandTransference_HadamardGelfand_Gelfand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
namespace Formalism.HadamardInequality.P
section Highest
variable {A : Type} [Ring A] {n : ℕ}
variable {M : Type} [AddCommGroup M] [Module A M]
end Highest
end Formalism.HadamardInequality.P


