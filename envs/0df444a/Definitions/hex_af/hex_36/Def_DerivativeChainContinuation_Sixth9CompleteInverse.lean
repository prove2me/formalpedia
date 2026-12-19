-- Prove2me | Definitions.hex_af.hex_36.Def_DerivativeChainContinuation_Sixth9CompleteInverse
-- name    : DerivativeChainContinuation_Sixth9CompleteInverse
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:04:17.52931+00:00
-- url     : https://prove2.me/theorems/af362c20-3ec5-47f4-942e-e7ad56adf157
-- title:
--   Sixth9Complete Inverse definitions
-- statement:
--   The complete family of inverse-branch functions and their indexing data for derivative row 9. The imported construction is retained exactly; root coverage and uniqueness statements are separate theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9InverseCentres : Fin 3 → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9InverseEquation : ℂ → Polynomial ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CompleteInverse.lean, lines 11-12, SHA-256 3612f04789869f5c46df84657acf8604d0fdad6a6d429d011dd7fd1a189a7382. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CompleteInverse.lean, lines 13-14, SHA-256 3612f04789869f5c46df84657acf8604d0fdad6a6d429d011dd7fd1a189a7382. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CompleteInverse.lean, lines 16-18, SHA-256 3612f04789869f5c46df84657acf8604d0fdad6a6d429d011dd7fd1a189a7382. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CompleteInverse.lean, lines 20-23, SHA-256 3612f04789869f5c46df84657acf8604d0fdad6a6d429d011dd7fd1a189a7382. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CompleteInverse.lean, lines 25-37, SHA-256 3612f04789869f5c46df84657acf8604d0fdad6a6d429d011dd7fd1a189a7382. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CompleteInverse.lean, lines 39-61, SHA-256 3612f04789869f5c46df84657acf8604d0fdad6a6d429d011dd7fd1a189a7382. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CompleteInverse.lean, lines 63-92, SHA-256 3612f04789869f5c46df84657acf8604d0fdad6a6d429d011dd7fd1a189a7382. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_9f.hex_ca.Def_DerivativeChainContinuation_FiniteInverseRootCover
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_89.hex_b4.Def_DerivativeChainContinuation_Sixth9CentreSeparation
import Definitions.hex_b9.hex_86.Def_DerivativeChainContinuation_Sixth9FastThreeBounds
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_4d.hex_a6.Def_DerivativeChainContinuation_Sixth9FastThreeIdentities
import Definitions.hex_d3.hex_e4.Def_DerivativeChainContinuation_Sixth9FastThreeValidated
import Definitions.hex_6f.hex_b1.Def_DerivativeChainContinuation_Sixth9FastTwoBounds
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_d8.hex_6b.Def_DerivativeChainContinuation_Sixth9FastTwoIdentities
import Definitions.hex_d5.hex_f6.Def_DerivativeChainContinuation_Sixth9FastTwoValidated
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_0f.hex_b5.Def_DerivativeChainContinuation_Sixth9PData
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction
import Theorems.hex_b5.hex_c8.Thm_DerivativeChainContinuation_sixth9_validated_inverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial

noncomputable def sixth9InverseCentres (i : Fin 3) : ℂ → ℂ :=
  ![sixth9P,sixth9FastTwoP,sixth9FastThreeP] i
noncomputable def sixth9InverseEquation (t : ℂ) : Polynomial ℂ :=
  C (sixth9G0 t)+C (sixth9G1 t)*X+C (sixth9G2 t)*X^2-C 2*X^3

theorem sixth9_inverse_equation_eval (t w : ℂ) :
    (sixth9InverseEquation t).eval w=sixth9G t w := by
  simp [sixth9InverseEquation,sixth9G]

theorem sixth9_inverse_equation_nonzero (t : ℂ) : sixth9InverseEquation t≠0 := by
  intro h
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
  norm_num [sixth9InverseEquation,coeff_add,coeff_sub,coeff_C_mul_X,coeff_C_mul_X_pow] at hh

theorem sixth9_inverse_equation_degree (t : ℂ) : (sixth9InverseEquation t).natDegree≤3 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · have hh : (C (sixth9G1 t)*X).natDegree≤1 := by
          simpa using natDegree_C_mul_X_pow_le (sixth9G1 t) 1
        exact hh.trans (by omega)
    · exact (natDegree_C_mul_X_pow_le (sixth9G2 t) 2).trans (by omega)
  · exact natDegree_C_mul_X_pow_le 2 3

theorem sixth9_inverse_cover (W : Fin 3 → ℂ → ℂ)
    (hnear : ∀ i t,‖t‖≤2 → ‖W i t-sixth9InverseCentres i t‖≤1/100000000)
    (hroot : ∀ i t,‖t‖≤2 → sixth9G t (W i t)=0)
    (t v : ℂ) (ht : ‖t‖≤2) (hv : sixth9G t v=0) : ∃ i,v=W i t := by
  have h10 : W 1 t≠W 0 t := certified_roots_distinct
    (sixth9FastTwoP t) (sixth9P t) (W 1 t) (W 0 t) (1/100000000) (1/2)
    (by norm_num) (sixth9_centres_separated_two t ht) (hnear 1 t ht) (hnear 0 t ht)
  have h20 : W 2 t≠W 0 t := certified_roots_distinct
    (sixth9FastThreeP t) (sixth9P t) (W 2 t) (W 0 t) (1/100000000) (1/2)
    (by norm_num) (sixth9_centres_separated_three t ht) (hnear 2 t ht) (hnear 0 t ht)
  have h21 : W 2 t≠W 1 t := certified_roots_distinct
    (sixth9FastThreeP t) (sixth9FastTwoP t) (W 2 t) (W 1 t) (1/100000000) (1/2)
    (by norm_num) (sixth9_centres_separated_fast t ht) (hnear 2 t ht) (hnear 1 t ht)
  have hinj : Function.Injective (fun i => W i t) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  apply finite_polynomial_roots_cover 3 (sixth9InverseEquation t)
    (sixth9_inverse_equation_nonzero t) (sixth9_inverse_equation_degree t) (fun i => W i t) hinj
  · intro i
    rw [sixth9_inverse_equation_eval]
    exact hroot i t ht
  · rw [sixth9_inverse_equation_eval]
    exact hv

theorem sixth9_complete_validated_inverse :
    ∃ W : Fin 3 → ℂ → ℂ,
      (∀ i t,‖t‖≤2 → ‖W i t-sixth9InverseCentres i t‖≤1/100000000 ∧ sixth9G t (W i t)=0) ∧
      (∀ i,DifferentiableOn ℂ (W i) (Metric.ball 0 2)) ∧
      (∀ i (x : ℝ),|x|≤2 → (W i (x:ℂ)).im=0) ∧
      (∀ t v : ℂ,‖t‖≤2 → sixth9G t v=0 → ∃ i,v=W i t) := by
  obtain ⟨W0,h0,d0,r0⟩ := sixth9_validated_inverse
  obtain ⟨W1,h1,d1,r1⟩ := sixth9FastTwo_validated_inverse
  obtain ⟨W2,h2,d2,r2⟩ := sixth9FastThree_validated_inverse
  let W : Fin 3 → ℂ → ℂ := ![W0,W1,W2]
  have hb : ∀ i t,‖t‖≤2 → ‖W i t-sixth9InverseCentres i t‖≤1/100000000 ∧ sixth9G t (W i t)=0 := by
    intro i t ht
    fin_cases i
    · exact h0 t ht
    · exact h1 t ht
    · exact h2 t ht
  refine ⟨W,hb,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
  · intro i x hx
    fin_cases i
    · exact r0 x hx
    · exact r1 x hx
    · exact r2 x hx
  · intro t v ht hv
    exact sixth9_inverse_cover W (fun i u hu => (hb i u hu).1)
      (fun i u hu => (hb i u hu).2) t v ht hv

end DerivativeChainContinuation


