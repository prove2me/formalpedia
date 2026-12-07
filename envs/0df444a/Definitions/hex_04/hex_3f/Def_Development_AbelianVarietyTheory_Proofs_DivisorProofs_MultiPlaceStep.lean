-- Prove2me | Definitions.hex_04.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiPlaceStep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiPlaceStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:35:26.207513+00:00
-- url     : https://prove2.me/theorems/043f264d-fa9c-54f2-abec-af525e3442d7
-- title:
--   Multi Place Step
-- statement:
--   Definitions and structural lemmas for Multi Place Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiPlaceStep.lean

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_d0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedHighestWeightVectorQuadraticSubquotStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
namespace GlobalTheory.HoweR.Places
section One
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
end One
section Quad
variable {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M]
end Quad
end GlobalTheory.HoweR.Places
end


