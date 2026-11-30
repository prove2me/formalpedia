-- Prove2me | solution 1 for GlobalTheory.coinvariant_vanish_above_top_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:48:14.130156+00:00
-- url     : https://prove2.me/submissions/7062721c-236a-4a2e-b3ce-a27982bb6819

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialReductionModElementaryStatement
import Definitions.hex_6b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanPsumEqSpanEsymm
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdeal
import Theorems.hex_ac.hex_a2.Thm_GlobalTheory_T_polynomial_reduction_mod_elementary
import Theorems.hex_3e.hex_48.Thm_GlobalTheory_span_psum_eq_span_esymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory
theorem _root_.solution :
    ∀ (N d : ℕ) (P : MvPolynomial (Fin N) ℝ), P.IsHomogeneous d → N * (N - 1) / 2 < d →
      P ∈ Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) := by
  intro N d P hP hd
  obtain ⟨R, hR, hPR⟩ := GlobalTheory.T.polynomial_reduction_mod_elementary N P
  rw [← GlobalTheory.span_psum_eq_span_esymm N] at hPR
  have hhom : (Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N)).IsHomogeneous
      (homogeneousSubmodule (Fin N) ℝ) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨k, -, rfl⟩
    refine ⟨k, ?_⟩
    rw [mem_homogeneousSubmodule]
    exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i k
  have h1 : homogeneousComponent d (P - R) ∈
      Ideal.span ((fun k => psum (Fin N) ℝ k) '' Set.Icc 1 N) :=
    homogeneousComponent_mem_of_mem hhom hPR d
  have h2 : homogeneousComponent d R = 0 := by
    clear hPR h1
    induction hR using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, rfl⟩ := hx
      have hdeg : m.degree ≤ N * (N - 1) / 2 := by
        rw [Finsupp.degree_eq_sum, ← Finset.sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i => i) N]
        exact Finset.sum_le_sum fun i _ => hm i
      have hx : (monomial m (1 : ℝ)).IsHomogeneous m.degree := isHomogeneous_monomial _ rfl
      rw [homogeneousComponent_of_mem hx, if_neg (by omega)]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  rw [map_sub, h2, sub_zero, homogeneousComponent_of_mem hP, if_pos rfl] at h1
  exact h1
end GlobalTheory
