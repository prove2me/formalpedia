-- Prove2me | Definitions.hex_64.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarNe
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarNe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T15:51:25.184235+00:00
-- url     : https://prove2.me/theorems/6461af43-f0f5-5ee0-992a-5486d4d3e696
-- title:
--   Exists Star Ne
-- statement:
--   Definitions and structural lemmas for Exists Star Ne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarNe.lean

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_db.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedGLEqOneOfLqPrinc
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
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
namespace GlobalTheory.Mem.Col2.AdT.PlaceUnder
end GlobalTheory.Mem.Col2.AdT.PlaceUnder


