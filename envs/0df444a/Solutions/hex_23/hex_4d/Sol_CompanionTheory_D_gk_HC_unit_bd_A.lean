-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.unit_bd_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:44:55.508134+00:00
-- url     : https://prove2.me/submissions/b4da50b0-6daa-4e65-85a6-d48f5825b5cc

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Theorems.hex_9b.hex_a8.Thm_CompanionTheory_D_gk_HC_compact_sq_le_A
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_cc.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_apply_mem_layer_succ_nc
import Theorems.hex_7f.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_exists_re_inner_casimirK_layer_le
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_55.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_layer_le_succ
import Theorems.hex_4a.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_re_inner_casimir_eq
import Theorems.hex_d9.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_re_inner_smul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E) {V : Submodule ℂ M} (hVf : FiniteDimensional ℂ V)
    (hVK : IsKStableSub ε E V) {c : ℝ} (hc : ∀ v, casimir E v = (c : ℂ) • v) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ), ∀ x ∈ layer ε E V k, ∀ a b,
      E a b x ∈ layer ε E V (k + 1) ∧ ‖E a b x‖ ≤ D * (k + 1) * ‖x‖ := by
  obtain ⟨R, hR0, hR⟩ := exists_re_inner_casimirK_layer_le hE hU hVf hVK
  set d := |nsq (rhoC ε)| + |c| with hd
  have hd0 : 0 ≤ d := by positivity
  refine ⟨R + d + 3, by positivity, fun k x hx a b => ⟨?_, ?_⟩⟩
  · by_cases h : ε a = ε b
    · exact layer_le_succ k (layer_kStable hE hVK k a b h x hx)
    · exact apply_mem_layer_succ_nc h hx
  have h1 := hR k x hx
  have hx2 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have h2 : ‖E a b x‖ ^ 2 ≤ ((R + √2 * k) ^ 2 + d) * ‖x‖ ^ 2 := by
    by_cases h : ε a = ε b
    · refine (compact_sq_le_A hU x h).trans (h1.trans (mul_le_mul_of_nonneg_right ?_ hx2))
      linarith [neg_abs_le (nsq (rhoC ε)), abs_nonneg c]
    · have h3 := re_inner_casimir_eq ε hU x
      rw [hc, re_inner_smul_self] at h3
      have h4 : ‖E a b x‖ ^ 2 ≤ ∑ a, ∑ b ∈ Finset.univ.filter (fun b => ε a ≠ ε b), ‖E a b x‖ ^ 2 :=
        le_trans (Finset.single_le_sum (f := fun b => ‖E a b x‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
          (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.univ.filter (fun b => ε a ≠ ε b), ‖E a b x‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a))
      have h5 := mul_le_mul_of_nonneg_right (neg_abs_le (nsq (rhoC ε))) hx2
      have h6 := mul_le_mul_of_nonneg_right (neg_abs_le c) hx2
      rw [hd]
      nlinarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hy0 : 0 ≤ R + √2 * k := by positivity
  have hy : R + √2 * k + d + 1 ≤ (R + d + 3) * (k + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hs hk, mul_nonneg hR0 hk, mul_nonneg hd0 hk]
  have h7 : (R + √2 * k) ^ 2 + d ≤ ((R + d + 3) * (k + 1)) ^ 2 :=
    le_trans (by nlinarith [mul_nonneg hy0 hd0]) (pow_le_pow_left₀ (by positivity) hy 2)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (h2.trans ?_)
  rw [mul_pow _ ‖x‖]
  exact mul_le_mul_of_nonneg_right h7 hx2
end CompanionTheory.D.gk.HC
