-- Prove2me | Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:46:00.019602+00:00
-- url     : https://prove2.me/theorems/1921e8b9-c617-45b1-8f7d-0b192e675d6a
-- title:
--   Sum Three
-- statement:
--   Definitions and structural lemmas for Sum Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalN.V
def WinC (c s : ℝ) (B : Multiset ℂ) : Prop :=
  (∀ b ∈ B, c < s * ‖b‖ ∧ ‖b‖ < s * c) ∧ ‖B.prod‖ = c ^ B.card
def Win (q : ℕ) (wt : ℝ) (B : Multiset ℂ) : Prop := WinC ((q : ℝ) ^ (wt / 2)) (Real.sqrt q) B
end UpperTheory.GalN.V


