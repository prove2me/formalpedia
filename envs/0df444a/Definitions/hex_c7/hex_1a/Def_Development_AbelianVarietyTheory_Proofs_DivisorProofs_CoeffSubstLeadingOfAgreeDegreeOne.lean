-- Prove2me | Definitions.hex_c7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstLeadingOfAgreeDegreeOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstLeadingOfAgreeDegreeOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:46:39.804162+00:00
-- url     : https://prove2.me/theorems/c71a902d-ad8b-53c0-8e2b-cb28c63e9b4e
-- title:
--   Coeff Subst Leading Of Agree Degree One
-- statement:
--   Definitions and structural lemmas for Coeff Subst Leading Of Agree Degree One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstLeadingOfAgreeDegreeOne.lean

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory
namespace LeadSubst
open MvPowerSeries
variable {σ τ R : Type*} [CommRing R]
def Near (n : ℕ) (P Q : MvPowerSeries τ R) : Prop :=
  (n : ℕ∞) ≤ P.order ∧ (n : ℕ∞) ≤ Q.order ∧ ((n + 1 : ℕ) : ℕ∞) ≤ (P - Q).order
end LeadSubst
end GlobalTheory


