-- Prove2me | Definitions.hex_b6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdAtEntryEqOneOfNotOver
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdAtEntryEqOneOfNotOver
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T15:51:18.980826+00:00
-- url     : https://prove2.me/theorems/b6f91b6c-2943-56ea-af6e-ee8912ec2334
-- title:
--   Ad At Entry Eq One Of Not Over
-- statement:
--   Definitions and structural lemmas for Ad At Entry Eq One Of Not Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdAtEntryEqOneOfNotOver.lean

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Mem.Col2.AdSupport
end GlobalTheory.Mem.Col2.AdSupport


