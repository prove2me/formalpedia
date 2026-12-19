-- Prove2me | Definitions.hex_87.hex_57.Def_DerivativeChainContinuation_Sixth11CompleteInverse
-- name    : DerivativeChainContinuation_Sixth11CompleteInverse
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:08:12.565029+00:00
-- url     : https://prove2.me/theorems/87578381-43b2-4373-b796-f8832777befe
-- title:
--   Sixth11Complete Inverse definitions
-- statement:
--   The complete family of inverse-branch functions and their indexing data for derivative row 11. The imported construction is retained exactly; root coverage and uniqueness statements are separate theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11InverseCentres : Fin 3 → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11InverseEquation : ℂ → Polynomial ℂ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CompleteInverse.lean, lines 11-12, SHA-256 8c440b5285e027e5d5fedd3ba7f7cccd0d8bd99e97562b6e3109d2eea0672dcb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CompleteInverse.lean, lines 13-14, SHA-256 8c440b5285e027e5d5fedd3ba7f7cccd0d8bd99e97562b6e3109d2eea0672dcb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CompleteInverse.lean, lines 16-18, SHA-256 8c440b5285e027e5d5fedd3ba7f7cccd0d8bd99e97562b6e3109d2eea0672dcb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CompleteInverse.lean, lines 20-26, SHA-256 8c440b5285e027e5d5fedd3ba7f7cccd0d8bd99e97562b6e3109d2eea0672dcb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CompleteInverse.lean, lines 28-32, SHA-256 8c440b5285e027e5d5fedd3ba7f7cccd0d8bd99e97562b6e3109d2eea0672dcb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CompleteInverse.lean, lines 34-46, SHA-256 8c440b5285e027e5d5fedd3ba7f7cccd0d8bd99e97562b6e3109d2eea0672dcb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CompleteInverse.lean, lines 48-71, SHA-256 8c440b5285e027e5d5fedd3ba7f7cccd0d8bd99e97562b6e3109d2eea0672dcb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CompleteInverse.lean, lines 73-102, SHA-256 8c440b5285e027e5d5fedd3ba7f7cccd0d8bd99e97562b6e3109d2eea0672dcb. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_9f.hex_ca.Def_DerivativeChainContinuation_FiniteInverseRootCover
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_69.hex_25.Def_DerivativeChainContinuation_Sixth11CentreSeparation
import Definitions.hex_52.hex_25.Def_DerivativeChainContinuation_Sixth11InversePolynomial
import Definitions.hex_26.hex_9d.Def_DerivativeChainContinuation_Sixth11OneBounds
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_65.hex_51.Def_DerivativeChainContinuation_Sixth11OneIdentities
import Definitions.hex_4b.hex_38.Def_DerivativeChainContinuation_Sixth11OneValidated
import Definitions.hex_3a.hex_b6.Def_DerivativeChainContinuation_Sixth11ThreeBounds
import Definitions.hex_ee.hex_73.Def_DerivativeChainContinuation_Sixth11ThreeData
import Definitions.hex_43.hex_84.Def_DerivativeChainContinuation_Sixth11ThreeIdentities
import Definitions.hex_85.hex_20.Def_DerivativeChainContinuation_Sixth11ThreeValidated
import Definitions.hex_93.hex_89.Def_DerivativeChainContinuation_Sixth11TwoBounds
import Definitions.hex_6c.hex_bc.Def_DerivativeChainContinuation_Sixth11TwoData
import Definitions.hex_fd.hex_17.Def_DerivativeChainContinuation_Sixth11TwoIdentities
import Definitions.hex_f4.hex_ed.Def_DerivativeChainContinuation_Sixth11TwoValidated
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Polynomial

noncomputable def sixth11InverseCentres (i : Fin 3) : ℂ → ℂ :=
  ![sixth11OneP,sixth11TwoP,sixth11ThreeP] i
noncomputable def sixth11InverseEquation (t : ℂ) : Polynomial ℂ :=
  C (sixth11G0 t)+C (sixth11G1 t)*X+C (sixth11G2 t)*X^2+C (sixth11G3 t)*X^3

theorem sixth11_inverse_equation_eval (t w : ℂ) :
    (sixth11InverseEquation t).eval w=sixth11G t w := by
  simp [sixth11InverseEquation,sixth11G]

theorem sixth11_leading_nonzero (t : ℂ) (ht : ‖t‖≤2) : sixth11G3 t≠0 := by
  intro h
  have he : t=12 := by
    dsimp only [sixth11G3] at h
    linear_combination (1/10:ℂ)*h
  rw [he] at ht
  norm_num at ht

theorem sixth11_inverse_equation_nonzero (t : ℂ) (ht : ‖t‖≤2) : sixth11InverseEquation t≠0 := by
  intro h
  have hh := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
  norm_num [sixth11InverseEquation,coeff_add,coeff_sub,coeff_C_mul_X,coeff_C_mul_X_pow] at hh
  exact sixth11_leading_nonzero t ht hh

theorem sixth11_inverse_equation_degree (t : ℂ) : (sixth11InverseEquation t).natDegree≤3 := by
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · simp
      · have hh : (C (sixth11G1 t)*X).natDegree≤1 := by
          simpa using natDegree_C_mul_X_pow_le (sixth11G1 t) 1
        exact hh.trans (by omega)
    · exact (natDegree_C_mul_X_pow_le (sixth11G2 t) 2).trans (by omega)
  · exact natDegree_C_mul_X_pow_le (sixth11G3 t) 3

theorem sixth11_inverse_cover (W : Fin 3 → ℂ → ℂ)
    (hnear : ∀ i t,‖t‖≤2 → ‖W i t-sixth11InverseCentres i t‖≤1/100000000)
    (hroot : ∀ i t,‖t‖≤2 → sixth11G t (W i t)=0)
    (t v : ℂ) (ht : ‖t‖≤5/4) (hv : sixth11G t v=0) : ∃ i,v=W i t := by
  have ht2 : ‖t‖≤2 := by linarith
  have h10 : W 1 t≠W 0 t := certified_roots_distinct
    (sixth11TwoP t) (sixth11OneP t) (W 1 t) (W 0 t) (1/100000000) (1/4)
    (by norm_num) (sixth11_centres_separated_two t ht) (hnear 1 t ht2) (hnear 0 t ht2)
  have h20 : W 2 t≠W 0 t := certified_roots_distinct
    (sixth11ThreeP t) (sixth11OneP t) (W 2 t) (W 0 t) (1/100000000) (1/4)
    (by norm_num) (sixth11_centres_separated_three t ht) (hnear 2 t ht2) (hnear 0 t ht2)
  have h21 : W 2 t≠W 1 t := certified_roots_distinct
    (sixth11ThreeP t) (sixth11TwoP t) (W 2 t) (W 1 t) (1/100000000) (1/4)
    (by norm_num) (sixth11_centres_separated_fast t ht) (hnear 2 t ht2) (hnear 1 t ht2)
  have hinj : Function.Injective (fun i => W i t) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  apply finite_polynomial_roots_cover 3 (sixth11InverseEquation t)
    (sixth11_inverse_equation_nonzero t (by linarith)) (sixth11_inverse_equation_degree t) (fun i => W i t) hinj
  · intro i
    rw [sixth11_inverse_equation_eval]
    exact hroot i t ht2
  · rw [sixth11_inverse_equation_eval]
    exact hv

theorem sixth11_complete_validated_inverse :
    ∃ W : Fin 3 → ℂ → ℂ,
      (∀ i t,‖t‖≤2 → ‖W i t-sixth11InverseCentres i t‖≤1/100000000 ∧ sixth11G t (W i t)=0) ∧
      (∀ i,DifferentiableOn ℂ (W i) (Metric.ball 0 2)) ∧
      (∀ i (x : ℝ),|x|≤2 → (W i (x:ℂ)).im=0) ∧
      (∀ t v : ℂ,‖t‖≤5/4 → sixth11G t v=0 → ∃ i,v=W i t) := by
  obtain ⟨W0,h0,d0,r0⟩ := sixth11One_validated_inverse
  obtain ⟨W1,h1,d1,r1⟩ := sixth11Two_validated_inverse
  obtain ⟨W2,h2,d2,r2⟩ := sixth11Three_validated_inverse
  let W : Fin 3 → ℂ → ℂ := ![W0,W1,W2]
  have hb : ∀ i t,‖t‖≤2 → ‖W i t-sixth11InverseCentres i t‖≤1/100000000 ∧ sixth11G t (W i t)=0 := by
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
    exact sixth11_inverse_cover W (fun i u hu => (hb i u hu).1)
      (fun i u hu => (hb i u hu).2) t v ht hv

end DerivativeChainContinuation


