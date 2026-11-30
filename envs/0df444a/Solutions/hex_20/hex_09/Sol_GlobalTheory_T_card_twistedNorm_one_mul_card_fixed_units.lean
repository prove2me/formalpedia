-- Prove2me | solution 1 for GlobalTheory.T.card_twistedNorm_one_mul_card_fixed_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:36:01.483129+00:00
-- url     : https://prove2.me/submissions/43cc2d60-808b-4c91-8c1b-764792542bb1

import Mathlib
import Definitions.hex_ba.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTwistedNormOneMulCardFixedUnits
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardTwistedNormOneMulCardFixedUnitsStatement
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_Shin_card_nrm_one_mul_card_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F F' : Type) [Field F] [Field F'] [Algebra F F'] [Finite F'] (s : F' ≃ₐ[F] F'), (∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) → ∀ (n : ℕ) (B : Subalgebra F' (Matrix (Fin n) (Fin n) F')), (∀ x ∈ B, x.map s ∈ B) → Nat.card {ε : GL (Fin n) F' // (ε : Matrix (Fin n) (Fin n) F') ∈ B ∧ nrm s ε = 1} * Nat.card {x : GL (Fin n) F // ((incl F F' n x : GL (Fin n) F') : Matrix (Fin n) (Fin n) F') ∈ B} = Nat.card {x : GL (Fin n) F' // (x : Matrix (Fin n) (Fin n) F') ∈ B} := by
  first | (exact @GlobalTheory.Shin.card_nrm_one_mul_card_fixed) | (exact GlobalTheory.Shin.card_nrm_one_mul_card_fixed) | (intros; apply GlobalTheory.Shin.card_nrm_one_mul_card_fixed  <;> assumption)
end _root_.GlobalTheory.T
