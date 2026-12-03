-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.unitApprox_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:02:49.203503+00:00
-- url     : https://prove2.me/submissions/95de42fe-44d1-4bfb-9282-9ed26f573c35

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_86.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_unitApprox_step
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_97.hex_b1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_assoc
import Theorems.hex_8f.hex_8d.Thm_GroundTheory_PAdicHodge_Laurent_cmul_rearrange
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_24.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_single_zero_one_cmul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hr : 0 < r) (hrs' : r ≤ s') (hs's : s' ≤ s) (hs1 : s < 1)
    (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖) (hn₀ : q' ≤ s ^ n₀)
    (hconv : ∀ ρ ∈ Set.Icc r s, ConvergesAt t ρ) (hμ : ∀ ρ ∈ Set.Icc r s, gaussNorm t ρ ≤ μ)
    (hμ1 : μ < 1) (j : ℕ) :
    ∃ W V t' : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt W ρ ∧ ConvergesAt V ρ) ∧
      cmul W V = Pi.single 0 1 ∧
      (∀ ρ ∈ Set.Icc r s, ConvergesAt t' ρ ∧ gaussNorm t' ρ ≤ μ) ∧
      (∀ ρ ∈ Set.Icc r s', gaussNorm t' ρ ≤ max ((s' / s) ^ n₀) (μ ^ (2 ^ j))) ∧
      Pi.single 0 1 + t = cmul W (Pi.single 0 1 + t') := by
  have hrs : r ≤ s := hrs'.trans hs's
  have hr1 : r < 1 := hrs.trans_lt hs1
  have hμ0 : 0 ≤ μ := (gaussNorm_nonneg hr).trans (hμ r ⟨le_rfl, hrs⟩)
  have hs0 : 0 < s := hr.trans_le hrs
  have hβ0 : 0 ≤ (s' / s) ^ n₀ := pow_nonneg (div_nonneg (hr.le.trans hrs') hs0.le) _
  have hβ1 : (s' / s) ^ n₀ ≤ 1 := pow_le_one₀ (div_nonneg (hr.le.trans hrs') hs0.le)
    (by rw [div_le_one hs0]; exact hs's)
  have d0 : ∀ ρ, ConvergesAt (Pi.single 0 (1 : K)) ρ := fun ρ => convergesAt_single 0 1 ρ
  induction j with
  | zero =>
    refine ⟨Pi.single 0 1, Pi.single 0 1, t, fun ρ _ _ => ⟨d0 ρ, d0 ρ⟩,
      cmul_single_zero_one _, fun ρ hρ => ⟨hconv ρ hρ, hμ ρ hρ⟩, fun ρ hρ => ?_,
      (single_zero_one_cmul _).symm⟩
    simp only [pow_zero, pow_one]
    exact le_max_of_le_right (hμ ρ ⟨hρ.1, hρ.2.trans hs's⟩)
  | succ j ih =>
    obtain ⟨W, V, tj, hWV, hWV1, htj, htj', hid⟩ := ih
    obtain ⟨G, Gi, t'', hGc, hGG, ht'', ht''', hid'⟩ := unitApprox_step hr hrs' hs's hs1 hq' hbig
      hn₀ (fun ρ hρ => (htj ρ hρ).1) (fun ρ hρ => (htj ρ hρ).2) hμ1
    refine ⟨cmul W G, cmul V Gi, t'', fun ρ h h1 => ⟨(hWV ρ h h1).1.cmul (hr.trans_le h)
      (hGc ρ h h1).1, (hWV ρ h h1).2.cmul (hr.trans_le h) (hGc ρ h h1).2⟩, ?_, ht'', ?_, ?_⟩
    · rw [cmul_rearrange hr (hWV r le_rfl hr1).1 (hGc r le_rfl hr1).1 (hWV r le_rfl hr1).2
        (hGc r le_rfl hr1).2, hWV1, hGG, cmul_single_zero_one]
    · intro ρ hρ
      have hρ0 := hr.trans_le hρ.1
      have hρs : ρ ∈ Set.Icc r s := ⟨hρ.1, hρ.2.trans hs's⟩
      set β := (s' / s) ^ n₀
      have hx0 := gaussNorm_nonneg (a := tj) hρ0
      have hm : gaussNorm tj ρ ≤ max β (μ ^ 2 ^ j) := htj' ρ hρ
      have hsq : gaussNorm tj ρ ^ 2 ≤ max β (μ ^ 2 ^ (j + 1)) := by
        rcases le_total β (μ ^ 2 ^ j) with h | h
        · rw [max_eq_right h] at hm
          refine le_max_of_le_right ?_
          rw [show μ ^ 2 ^ (j + 1) = (μ ^ 2 ^ j) ^ 2 by rw [pow_succ, pow_mul]]
          exact pow_le_pow_left₀ hx0 hm 2
        · rw [max_eq_left h] at hm
          refine le_max_of_le_left ?_
          calc gaussNorm tj ρ ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hx0 hm 2
            _ ≤ β := by rw [sq]; exact mul_le_of_le_one_left hβ0 hβ1
      exact (ht''' ρ hρ).trans (max_le (le_max_left _ _) hsq)
    · have c1 := (hWV r le_rfl hr1).1
      have c2 := (hGc r le_rfl hr1).1
      have c3 : ConvergesAt (Pi.single 0 1 + t'') r := (d0 r).add hr (ht'' r ⟨le_rfl, hrs⟩).1
      rw [hid, hid', cmul_assoc hr c1 c2 c3]
end GroundTheory.PAdicHodge.Laurent
