-- Prove2me | Definitions.hex_48.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeftNondeg
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LeftNondeg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:58.366474+00:00
-- url     : https://prove2.me/theorems/48491353-04ac-5a24-9860-352dbbb0a377
-- title:
--   Left Nondeg
-- statement:
--   Definitions and structural lemmas for Left Nondeg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LeftNondeg.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace GlobalTheory.PD
open GlobalTheory.EtC
def Hyps : Prop :=
  A1 ∧ A2 ∧ A3 ∧ A4 ∧ A5 ∧ DivisorNaturality ∧ DivisorRingCompatibility ∧ DivisorSupportCondition ∧ DivisorAdditivity ∧ A7 ∧ A8 ∧ A9 ∧ A10 ∧ A11 ∧
  B1 ∧ B2 ∧ B3 ∧ B4 ∧ B5 ∧ DivisorPicardCompatibility ∧ B6h1 ∧ B7 ∧ C1 ∧ C2 ∧ C3 ∧ C4 ∧ C5 ∧ D1 ∧ D2 ∧ D3 ∧
  E1 ∧ E2 ∧ E3 ∧ E4 ∧ E6
def LeftNondeg (q : ℕ) (E : Spc) (d : ℕ) (n i : ℤ) : Prop :=
  ∀ a : Ht q E n i, a ≠ 0 → ∃ b : Ht q E (2 * d - n) (d - i), cup q a b ≠ 0
end GlobalTheory.PD
end


