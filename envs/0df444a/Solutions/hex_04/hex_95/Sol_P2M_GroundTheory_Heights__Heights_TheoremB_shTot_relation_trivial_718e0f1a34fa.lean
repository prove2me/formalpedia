-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_shTot_relation_trivial_718e0f1a34fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:20:48.313562+00:00
-- url     : https://prove2.me/submissions/d3924f3b-420f-44b7-b01b-d7e97f8aa30b

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent
import Theorems.hex_ef.hex_89.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_lineClass_pow_mem_bb3cf71b02df
import Theorems.hex_40.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_eval_shTotForm_single_0c9b03d21da0
import Theorems.hex_3e.hex_92.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_shOn_apply_b626db1c6765
import Theorems.hex_b1.hex_31.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_totOn_apply_1282bd578625
import Theorems.hex_dc.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Flag_blockVandermonde_ne_zero_737fbd71d1a2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (hSh : ShOfPower.Statement) (hTot : TotOfPower.Statement)
    (hEval : DegPolyEval.Statement) (hC : CFlPos.Statement) (a b : Fin d.f → ℚ)
    (hab : ∑ τ, a τ • shOn d τ + ∑ τ, b τ • totOn d τ = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨c, hc, hdeg⟩ := hC d
  have hD : ((d.D + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hval : ∀ u : Idx d → ℚ, eval u (degPoly d * shTotForm d a b) = 0 := by
    intro u
    have h1 := LinearMap.congr_fun hab ⟨_, lineClass_pow_mem d u⟩
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, shOn_apply, totOn_apply, hSh d, hTot d] at h1
    rw [eval_mul, hEval, shTotForm]
    simp only [map_sum, map_add, map_mul, eval_C, eval_X]
    have h2 : -((d.D + 1 : ℕ) : ℚ) * (degAt d u * ∑ τ : Fin d.f,
        (a τ * ∑ i ∈ univ.filter (fun i : Fin d.N => i.val < d.j), u (τ, i) +
          b τ * ∑ i : Fin d.N, u (τ, i))) = 0 := by
      rw [← h1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun τ _ => by ring)
    exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr hD)
  have hzero : degPoly d * shTotForm d a b = 0 :=
    MvPolynomial.funext (fun u => by rw [hval u, map_zero])
  rw [hdeg, mul_assoc] at hzero
  have hform : shTotForm d a b = 0 := by
    rcases mul_eq_zero.mp hzero with h | h
    · exact absurd (C_eq_zero.mp h) hc.ne'
    · exact (mul_eq_zero.mp h).resolve_left (RestTerms.Flag.blockVandermonde_ne_zero _ _)
  have hb : ∀ τ, b τ = 0 := by
    intro τ
    have h := eval_shTotForm_single d a b τ ⟨d.N - 1, by have := d.two_le_N; omega⟩
    rw [hform, map_zero, if_neg (by have := d.j_lt_N; simp; omega), zero_add] at h
    exact h.symm
  refine ⟨funext fun τ => ?_, funext hb⟩
  have h := eval_shTotForm_single d a b τ ⟨0, by have := d.two_le_N; omega⟩
  rw [hform, map_zero, if_pos (by have := d.one_le_j; simp; omega), hb τ, add_zero] at h
  exact h.symm
end GroundTheory.Heights₂.Heights.TheoremB
