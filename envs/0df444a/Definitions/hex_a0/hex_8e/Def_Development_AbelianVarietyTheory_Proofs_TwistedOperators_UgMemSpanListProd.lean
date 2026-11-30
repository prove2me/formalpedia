-- Prove2me | Definitions.hex_a0.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UgMemSpanListProd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:49:48.972048+00:00
-- url     : https://prove2.me/theorems/a08e1e40-926d-4b6f-a21c-600b9dff8c57
-- title:
--   Ug Mem Span List Prod
-- statement:
--   Definitions and structural lemmas for Ug Mem Span List Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UgMemSpanListProd.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_f5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymbolCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.InducedPBW
noncomputable section
namespace GlobalTheory.InducedPBW
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
end GlobalTheory.InducedPBW


