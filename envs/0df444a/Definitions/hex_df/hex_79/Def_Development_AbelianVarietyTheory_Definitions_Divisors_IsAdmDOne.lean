-- Prove2me | Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmDOne
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmDOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:00:15.137907+00:00
-- url     : https://prove2.me/theorems/df79c944-6615-5eea-a095-ac35614e16bb
-- title:
--   Is Adm DOne
-- statement:
--   Definitions and structural lemmas for Is Adm DOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAdmDOne.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.AdmBr
open Formalism.Per
variable {l : ℕ} [Fact l.Prime]
def IsAdmD (q : ℚ_[l] →+* BdR l) (S : Set (BdR l)) {d : ℕ} (G : Subgroup (Gq l)) (r : G → Matrix (Fin d) (Fin d) ℚ_[l]) : Prop :=
  ∃ P Q : Matrix (Fin d) (Fin d) (BdR l), (∀ i j, P i j ∈ S ∧ Q i j ∈ S) ∧ P * Q = 1 ∧
    ∀ σ : G, (r σ).map q * P.map (σD σ.1) = P
end GlobalTheory.AdmBr


