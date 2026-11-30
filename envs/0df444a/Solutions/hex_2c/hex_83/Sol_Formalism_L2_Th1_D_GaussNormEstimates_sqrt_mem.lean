-- Prove2me | solution 1 for Formalism.L2.Th1.D.GaussNormEstimates.sqrt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:25:39.197333+00:00
-- url     : https://prove2.me/submissions/1c038671-bb86-4613-942f-81fe5eab7ed3

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_a4.hex_bb.Thm_Formalism_L2_Th1_D_GaussNormEstimates_mu_mem_Kur
import Theorems.hex_5a.hex_1d.Thm_Formalism_L2_Th1_D_GaussNormEstimates_isClosed_Kur
import Theorems.hex_96.hex_91.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_two
import Theorems.hex_12.hex_cc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_exists_root_close
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates
variable {l : ℕ} [hl : Fact l.Prime]
namespace Formalism.L2.Th1.D.GaussNormEstimates
theorem _root_.solution (h2 : 2 < l) (r : ℂ_[l]) (c : ℤ) (hr : r ^ 2 = (c : ℂ_[l])) (hc : ¬ (l : ℤ) ∣ c) :
    r ∈ MaximalUnramifiedExtension l := by
  have hr1 : ‖r‖ = 1 := by
    have h1 : ‖r‖ ^ 2 = 1 := by rw [← norm_pow, hr, normZ_one hc]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h1
  obtain ⟨k, hk⟩ : ∃ k, l = 2 * k + 1 := by
    rcases hl.out.eq_two_or_odd' with h | h
    · omega
    · exact h
  have hexp : l ^ 2 - 1 = 2 * ((l - 1) * (k + 1)) := by
    have h1 : l - 1 = 2 * k := by omega
    rw [h1]
    apply Nat.sub_eq_of_eq_add
    rw [hk]; ring
  have hc0 : (c : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hc
  have hdvd : (l : ℤ) ∣ c ^ ((l - 1) * (k + 1)) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one hc0, one_pow, sub_self]
  have hclose : ‖r ^ (l ^ 2 - 1) - 1‖ < 1 := by
    rw [hexp, pow_mul, hr]
    have := normZ_lt.2 hdvd
    push_cast at this
    exact this
  obtain ⟨η, hη, hηr⟩ := exists_root_close r hclose
  have hpos : 0 < l ^ 2 - 1 := by
    rw [hexp]; have : 0 < l - 1 := by omega
    positivity
  have hnd : ¬ l ∣ l ^ 2 - 1 := by
    intro hd
    have h1 : l ∣ l ^ 2 := dvd_pow_self l (by norm_num)
    have h2 : l ∣ 1 := by
      have := (Nat.dvd_sub h1 hd)
      rwa [Nat.sub_sub_self (by omega)] at this
    exact hl.out.one_lt.ne' (Nat.dvd_one.1 h2)
  have hηK : η ∈ MaximalUnramifiedExtension l := mu_mem_Kur hpos hnd hη
  set δ : ℝ := ‖η - r‖ with hδ
  have hδ1 : δ < 1 := by rw [hδ, norm_sub_rev]; exact hηr
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have key : ∀ n : ℕ, ∃ x ∈ MaximalUnramifiedExtension l, ‖x - r‖ ≤ δ ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨η, hηK, by simp [hδ]⟩
    | succ n ih =>
      obtain ⟨x, hx, hxr⟩ := ih
      have hlt : ‖x - r‖ < 1 := lt_of_le_of_lt hxr (pow_lt_one₀ hδ0 hδ1 (by omega))
      have hx1 : ‖x‖ = 1 := norm_one_of_close hlt hr1
      have hx0 : x ≠ 0 := by
        intro h; rw [h, norm_zero] at hx1; exact zero_ne_one hx1
      have h20 : (2 : ℂ_[l]) ≠ 0 := two_ne_zero
      refine ⟨(x ^ 2 + (c : ℂ_[l])) / (2 * x), ?_, ?_⟩
      · refine (MaximalUnramifiedExtension l).div_mem ((MaximalUnramifiedExtension l).add_mem ((MaximalUnramifiedExtension l).pow_mem hx 2) (intCast_mem _ c))
          ((MaximalUnramifiedExtension l).mul_mem ?_ hx)
        exact_mod_cast natCast_mem (MaximalUnramifiedExtension l) 2
      · have he : (x ^ 2 + (c : ℂ_[l])) / (2 * x) - r = (x - r) ^ 2 / (2 * x) := by
          rw [← hr]; field_simp; ring
        rw [he, norm_div, norm_mul, norm_two h2, hx1, norm_pow]
        simp only [mul_one, div_one]
        calc ‖x - r‖ ^ 2 = ‖x - r‖ * ‖x - r‖ := sq _
          _ ≤ δ ^ (n + 1) * δ := by
              refine mul_le_mul hxr ?_ (norm_nonneg _) (pow_nonneg hδ0 _)
              refine hxr.trans ?_
              calc δ ^ (n + 1) ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0 hδ1.le (by omega)
                _ = δ := pow_one δ
          _ = δ ^ (n + 1 + 1) := (pow_succ _ _).symm
  have hcl : r ∈ closure (MaximalUnramifiedExtension l : Set ℂ_[l]) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hδ1
    obtain ⟨x, hx, hxr⟩ := key n
    refine ⟨x, hx, ?_⟩
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt hxr (lt_of_le_of_lt ?_ hn)
    exact pow_le_pow_of_le_one hδ0 hδ1.le (by omega)
  rwa [isClosed_Kur.closure_eq] at hcl
end Formalism.L2.Th1.D.GaussNormEstimates
