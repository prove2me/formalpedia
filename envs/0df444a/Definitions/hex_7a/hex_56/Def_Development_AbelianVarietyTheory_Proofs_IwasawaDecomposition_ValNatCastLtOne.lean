-- Prove2me | Definitions.hex_7a.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValNatCastLtOne
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValNatCastLtOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:24:22.976439+00:00
-- url     : https://prove2.me/theorems/7a566140-8d08-500d-bc25-54bcdeea38fe
-- title:
--   Val Nat Cast Lt One
-- statement:
--   Definitions and structural lemmas for Val Nat Cast Lt One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValNatCastLtOne.lean

import Mathlib
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.UG Formalism.L2.Forms Matrix
open scoped TensorProduct
namespace GlobalTheory.Mem.LevCong
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.Mem.LevCong


