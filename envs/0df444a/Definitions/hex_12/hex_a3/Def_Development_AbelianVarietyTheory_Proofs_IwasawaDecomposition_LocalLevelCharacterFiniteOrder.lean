-- Prove2me | Definitions.hex_12.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLevelCharacterFiniteOrder
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLevelCharacterFiniteOrder
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T21:51:32.910207+00:00
-- url     : https://prove2.me/theorems/12a3f7a1-97b2-59ad-b571-de27bb37431f
-- title:
--   Local Level Character Finite Order
-- statement:
--   Definitions and structural lemmas for Local Level Character Finite Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalLevelCharacterFiniteOrder.lean

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_81.hex_f6.Def_Formalism_LocalToGlobal_Columns_ChainTwFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.ChEx
end GlobalTheory.Mem.Col2.ChEx


