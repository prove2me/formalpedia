-- Prove2me | Definitions.hex_15.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CxFactsOfPrims
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CxFactsOfPrims
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:29:55.696959+00:00
-- url     : https://prove2.me/theorems/154c3b43-b0eb-5976-810e-e27045c1693a
-- title:
--   Cx Facts Of Prims
-- statement:
--   Definitions and structural lemmas for Cx Facts Of Prims, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CxFactsOfPrims.lean

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField GlobalTheory.Mem.SJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.SJ
end GlobalTheory.Mem.SJ


