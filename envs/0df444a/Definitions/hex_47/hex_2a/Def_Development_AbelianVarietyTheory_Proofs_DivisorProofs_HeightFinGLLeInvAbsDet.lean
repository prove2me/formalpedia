-- Prove2me | Definitions.hex_47.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFinGLLeInvAbsDet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFinGLLeInvAbsDet
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T16:26:43.263645+00:00
-- url     : https://prove2.me/theorems/472a1a84-a2ad-4b2a-b43d-4e94aefeb60d
-- title:
--   Height Fin GLLe Inv Abs Det
-- statement:
--   Definitions and structural lemmas for Height Fin GLLe Inv Abs Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightFinGLLeInvAbsDet.lean

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HenQ
open GlobalTheory.CuspRep (GA Af finGL)
noncomputable section
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace GlobalTheory.HenQ
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end GlobalTheory.HenQ
namespace GlobalTheory.HenQ
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end GlobalTheory.HenQ


