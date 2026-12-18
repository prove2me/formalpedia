-- Prove2me | Definitions.hex_82.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelSectionsCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelSectionsCompatibleStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:05:17.270807+00:00
-- url     : https://prove2.me/theorems/829e76a4-a111-5034-b0ac-d33569fe2704
-- title:
--   Normal Model Sections Compatible Statement
-- statement:
--   Definitions and structural lemmas for Normal Model Sections Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalModelSectionsCompatibleStatement.lean

import Mathlib
import Definitions.hex_5b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelSectionsCompatible
import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_df.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRingOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.PerfdLat GlobalTheory.Published GlobalTheory.GroupBplus GlobalTheory.BplusDescent


