-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.tendsto_gaussNorm_norm1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:07:37.492832+00:00
-- url     : https://prove2.me/submissions/2e824ad0-3cac-4f55-b1fc-a2ca3249d219

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_30.hex_f3.Def_GroundTheory_PAdicHodge_RobbaLazard
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Theorems.hex_f7.hex_bf.Thm_GroundTheory_PAdicHodge_Robba_gaussNorm_nonneg_alt
import Theorems.hex_3a.hex_e1.Thm_GroundTheory_PAdicHodge_Robba_norm_coeff_le_norm1
import Theorems.hex_c9.hex_98.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_finite_le
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_40.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_tendsto
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f : Robba K} (hf : f ∈ bounded K) :
    Tendsto (fun ρ => gaussNorm f.coeff ρ) (𝓝[<] 1) (𝓝 (norm1 f)) := by
  obtain ⟨r, hr0, hr1, hc⟩ := exists_common f f
  have hI : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Set.Ioo r 1 := Ioo_mem_nhdsLT hr1
  refine tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩
  ·
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hx
    have hlim : Tendsto (fun ρ : ℝ => ‖f.coeff n‖ * ρ ^ n) (𝓝[<] 1) (𝓝 (‖f.coeff n‖ * 1 ^ n)) :=
      ((continuousAt_zpow₀ (1 : ℝ) n (Or.inl one_ne_zero)).tendsto.const_mul _).mono_left
        nhdsWithin_le_nhds
    rw [one_zpow, mul_one] at hlim
    filter_upwards [hI, hlim.eventually (lt_mem_nhds hn)] with ρ hρ h1
    exact h1.trans_le ((hc ρ hρ.1.le hρ.2).1.le_gaussNorm n)
  ·
    have hM : norm1 f < x := hx
    set ε := (x - norm1 f) / 2 with hε_def
    have hε : 0 < ε := by rw [hε_def]; linarith
    have hF := (hc r le_rfl hr1).1.finite_le hε
    have hev : ∀ n ∈ hF.toFinset, ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ‖f.coeff n‖ * ρ ^ n < norm1 f + ε := by
      intro n _
      have hlim : Tendsto (fun ρ : ℝ => ‖f.coeff n‖ * ρ ^ n) (𝓝[<] 1)
          (𝓝 (‖f.coeff n‖ * 1 ^ n)) :=
        ((continuousAt_zpow₀ (1 : ℝ) n (Or.inl one_ne_zero)).tendsto.const_mul _).mono_left
          nhdsWithin_le_nhds
      rw [one_zpow, mul_one] at hlim
      exact hlim.eventually (gt_mem_nhds (lt_of_le_of_lt (norm_coeff_le_norm1 hf n)
        (by linarith)))
    have hall := (Finset.eventually_all hF.toFinset).2 hev
    filter_upwards [hI, hall] with ρ hρ hfin
    have hρ0 : 0 < ρ := hr0.trans hρ.1
    refine lt_of_le_of_lt (gaussNorm_le fun n => ?_) (by linarith : norm1 f + ε < x)
    by_cases hn : n ∈ hF.toFinset
    · exact (hfin n hn).le
    · simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hn
      rcases le_or_gt 0 n with h0 | h0
      · calc ‖f.coeff n‖ * ρ ^ n ≤ ‖f.coeff n‖ * 1 :=
              mul_le_mul_of_nonneg_left (zpow_le_one₀ hρ0 hρ.2.le h0) (norm_nonneg _)
          _ ≤ norm1 f + ε := by rw [mul_one]; linarith [norm_coeff_le_norm1 hf n]
      · have : ρ ^ n ≤ r ^ n := by
          rw [show ρ ^ n = (ρ ^ (-n))⁻¹ by rw [zpow_neg, inv_inv],
            show r ^ n = (r ^ (-n))⁻¹ by rw [zpow_neg, inv_inv]]
          exact inv_anti₀ (by positivity) (zpow_le_zpow_left₀ (by omega) hr0.le hρ.1.le)
        calc ‖f.coeff n‖ * ρ ^ n ≤ ‖f.coeff n‖ * r ^ n :=
              mul_le_mul_of_nonneg_left this (norm_nonneg _)
          _ ≤ ε := hn.le
          _ ≤ norm1 f + ε := by linarith [gaussNorm_nonneg_alt f]
end GroundTheory.PAdicHodge.Robba
