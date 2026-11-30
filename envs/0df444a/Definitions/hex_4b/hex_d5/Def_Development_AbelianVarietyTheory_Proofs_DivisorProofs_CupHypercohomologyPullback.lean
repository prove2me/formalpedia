-- Prove2me | Definitions.hex_4b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullback
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:12:14.241898+00:00
-- url     : https://prove2.me/theorems/4bd5d317-db08-58f8-9f98-1db310ed339e
-- title:
--   Cup Hypercohomology Pullback
-- statement:
--   Definitions and structural lemmas for Cup Hypercohomology Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CupHypercohomologyPullback.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC
namespace CupPull
end CupPull
end GlobalTheory.EtC


