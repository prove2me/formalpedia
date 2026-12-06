-- Prove2me | Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerDerivativeSliceDirectionalAddPhase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerDerivativeSliceDirectionalAddPhase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:11:34.074771+00:00
-- url     : https://prove2.me/theorems/a37697ea-54e6-5452-adba-2d8c9375cd86
-- title:
--   Schroedinger Derivative Slice Directional Add Phase
-- statement:
--   Definitions and structural lemmas for Schroedinger Derivative Slice Directional Add Phase, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchroedingerDerivativeSliceDirectionalAddPhase.lean

import Mathlib
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace GlobalTheory.ArchDeriv
variable (F : Type) [Field F] [NumberField F] {κ : Type} [Fintype κ]
end GlobalTheory.ArchDeriv
open GlobalTheory.ArchDeriv
namespace GlobalTheory.WeilL2Words
end GlobalTheory.WeilL2Words
end


