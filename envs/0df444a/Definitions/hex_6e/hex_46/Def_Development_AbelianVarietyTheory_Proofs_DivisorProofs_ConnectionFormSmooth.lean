-- Prove2me | Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:32:17.535621+00:00
-- url     : https://prove2.me/theorems/6e46abd7-7b43-42d6-b0c1-a84bb2729968
-- title:
--   Connection Form Smooth
-- statement:
--   Definitions and structural lemmas for Connection Form Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionFormSmooth.lean

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsionForm.ConnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
end GlobalTheory.TorsionForm.ConnSmooth


