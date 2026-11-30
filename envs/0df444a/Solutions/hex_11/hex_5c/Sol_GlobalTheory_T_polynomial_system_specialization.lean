-- Prove2me | solution 1 for GlobalTheory.T.polynomial_system_specialization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:11:12.007029+00:00
-- url     : https://prove2.me/submissions/d72c2560-687a-4ac7-a692-b844f8c37eb1

import Mathlib
import Definitions.hex_52.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemSpecialization
import Mathlib
import Definitions.hex_b5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSystemSpecializationStatement
import Theorems.hex_a5.hex_41.Thm_GlobalTheory_fg_field_structure_specialisation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k C : Type) [Field k] [CharZero k] [Field C] [Algebra k C] (m : ℕ) (a : Fin m → C), ∃ (d : ℕ) (t : Fin d → C) (θ : C) (P : Polynomial (MvPolynomial (Fin d) k)) (Δ : MvPolynomial (Fin d) k) (Q : Fin m → Polynomial (MvPolynomial (Fin d) k)), P.Monic ∧ Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ P = 0 ∧ MvPolynomial.aeval t Δ ≠ 0 ∧ (∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) = MvPolynomial.aeval t Δ * a j) ∧ ∀ (B : Type) [Field B] [Algebra k B] (t' : Fin d → B) (θ' : B), MvPolynomial.aeval t' Δ ≠ 0 → Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' P = 0 → ∃ f : Algebra.adjoin k (Set.range a) →ₐ[k] B, ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t').toRingHom θ' (Q j) = MvPolynomial.aeval t' Δ * f ⟨a j, Algebra.subset_adjoin (Set.mem_range_self j)⟩ := by
  first | exact @GlobalTheory.fg_field_structure_specialisation | exact GlobalTheory.fg_field_structure_specialisation | (intros; apply GlobalTheory.fg_field_structure_specialisation <;> assumption)
end _root_.GlobalTheory.T
