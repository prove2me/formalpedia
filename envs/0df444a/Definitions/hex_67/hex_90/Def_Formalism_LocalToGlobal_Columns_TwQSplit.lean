-- Prove2me | Definitions.hex_67.hex_90.Def_Formalism_LocalToGlobal_Columns_TwQSplit
-- name    : Formalism_LocalToGlobal_Columns_TwQSplit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:22:57.911756+00:00
-- url     : https://prove2.me/theorems/679097db-29c1-5334-b123-499e024a416b
-- title:
--   Tw QSplit
-- statement:
--   Definitions and structural lemmas for Tw QSplit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQSplit.lean

import Definitions.hex_73.hex_08.Def_Formalism_LocalToGlobal_Columns_TiedGlSplit
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.UG Formalism.L2.DIV
section Split
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : Formalism.BasicNotions.CMData F E)
end Split
end Formalism.L2.Col


