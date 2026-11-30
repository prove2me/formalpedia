-- Prove2me | Definitions.hex_f1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmooth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:06.912408+00:00
-- url     : https://prove2.me/theorems/f1503fd6-eb13-41d7-b296-989d454d443d
-- title:
--   Horizontal Lift Smooth
-- statement:
--   Definitions and structural lemmas for Horizontal Lift Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HorizontalLiftSmooth.lean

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
namespace GlobalTheory.HorSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
end GlobalTheory.HorSmooth


