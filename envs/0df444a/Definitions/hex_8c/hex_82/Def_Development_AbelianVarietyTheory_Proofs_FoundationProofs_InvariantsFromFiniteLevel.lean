-- Prove2me | Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantsFromFiniteLevel
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantsFromFiniteLevel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:08:40.763218+00:00
-- url     : https://prove2.me/theorems/8c82121f-23a4-56fd-97f4-6e094ee4290e
-- title:
--   Invariants From Finite Level
-- statement:
--   Definitions and structural lemmas for Invariants From Finite Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InvariantsFromFiniteLevel.lean

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_f7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralTraceEqZetaSubOneTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
namespace GlobalTheory.K5.FinLevel
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
end GlobalTheory.K5.FinLevel
namespace GlobalTheory.K5.FinLevel
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
def gens (T : Tower p Ω) (n : ℕ) : Set Ω :=
  Set.range (algebraMap (O0 p) Ω) ∪ T.ζ '' Set.Iic n ∪ T.qq '' Set.Iic n
end GlobalTheory.K5.FinLevel
namespace GlobalTheory.K5.FinLevel
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
end GlobalTheory.K5.FinLevel
namespace GlobalTheory.K5.FinLevel
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
end GlobalTheory.K5.FinLevel


