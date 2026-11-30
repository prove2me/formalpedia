-- Prove2me | Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:49:36.517934+00:00
-- url     : https://prove2.me/theorems/1917cf34-010c-5915-8bbd-2c39c88b3e09
-- title:
--   Eventually Of Forall
-- statement:
--   Definitions and structural lemmas for Eventually Of Forall, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyOfForall.lean

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal
namespace GlobalTheory.LatModel
def IsPlaceOver (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (k : IntermediateField ℚ ℂ)
    (R : Subring ℂ) : Prop :=
  IsDiscreteValuationRing R ∧ (∀ x ∈ R, Sz l lam 0 x) ∧ ∀ x ∈ k, Sz l lam 0 x → x ∈ R
def Eventually (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (P : Subring ℂ → Prop) : Prop :=
  ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ∀ R, IsPlaceOver l lam k R → P R
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
end GlobalTheory.LatModel


