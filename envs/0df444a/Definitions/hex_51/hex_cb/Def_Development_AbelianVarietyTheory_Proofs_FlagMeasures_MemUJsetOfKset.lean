-- Prove2me | Definitions.hex_51.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemUJsetOfKset
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T03:35:40.883473+00:00
-- url     : https://prove2.me/theorems/51cbc4e4-aa87-4be3-baf4-ceff46aaa31e
-- title:
--   Mem UJset Of Kset
-- statement:
--   Definitions and structural lemmas for Mem UJset Of Kset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemUJsetOfKset.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace ComplexOrder
namespace GlobalTheory
namespace LowKProj
section General
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end General
end LowKProj
end GlobalTheory


