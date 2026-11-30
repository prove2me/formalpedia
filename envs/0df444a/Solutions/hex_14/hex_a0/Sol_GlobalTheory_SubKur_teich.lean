-- Prove2me | solution 1 for GlobalTheory.SubKur.teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:27.502082+00:00
-- url     : https://prove2.me/submissions/2105a233-b455-4adb-b529-94beb2e75809

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
import Theorems.hex_e3.hex_fc.Thm_GlobalTheory_SubKur_norm_pow_l_pow_sub_le
import Theorems.hex_b4.hex_5f.Thm_GlobalTheory_SubKur_norm_l_lt_one
import Theorems.hex_be.hex_0f.Thm_GlobalTheory_SubKur_norm_l_pos
import Theorems.hex_07.hex_3a.Thm_GlobalTheory_SubKur_mem_Kur_of_pow_eq
import Theorems.hex_63.hex_bb.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubKur
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM Filter Topology
variable {l : ℕ} [Fact l.Prime]
variable (F : Subfield ℂ_[l]) (N : ℕ)
namespace GlobalTheory.SubKur
theorem _root_.solution (hN : 0 < N) (G : Subfield ℂ_[l]) (hGc : IsClosed (G : Set ℂ_[l]))
    (hG : ∀ y ∈ G, ‖y‖ ≤ 1 → ‖y ^ (l ^ N) - y‖ ≤ ‖(l : ℂ_[l])‖) {x : ℂ_[l]} (hx : x ∈ G) (hx1 : ‖x‖ ≤ 1) :
    ∃ t ∈ G, t ∈ MaximalUnramifiedExtension l ∧ ‖x - t‖ ≤ ‖(l : ℂ_[l])‖ := by
  set q := l ^ N
  set L := ‖(l : ℂ_[l])‖ with hL
  have hl1 : L < 1 := norm_l_lt_one
  have hl0 : 0 < L := norm_l_pos
  let y : ℕ → ℂ_[l] := fun n => x ^ (q ^ n)
  have hys : ∀ n, y (n + 1) = y n ^ q := fun n => by
    simp only [y, pow_succ, pow_mul]
  have hy1 : ∀ n, ‖y n‖ ≤ 1 := fun n => by
    simp only [y, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1
  have hyG : ∀ n, y n ∈ G := fun n => G.pow_mem hx _
  have hLN : L ^ N ≤ L := pow_le_of_le_one hl0.le hl1.le hN.ne'
  have hstep : ∀ n, ‖y (n + 1) - y n‖ ≤ L * L ^ n := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, hys]
      simpa [y] using hG x hx hx1
    | succ n ih =>
      have hd : ‖y (n + 1) - y n‖ ≤ L := ih.trans (mul_le_of_le_one_right hl0.le (pow_le_one₀ hl0.le hl1.le))
      rw [hys (n + 1), hys n]
      calc _ ≤ L ^ N * ‖y (n + 1) - y n‖ :=
            norm_pow_l_pow_sub_le l hl1.le (hy1 _) (hy1 _) (hys n ▸ hd) N |>.trans_eq' (by rw [hys n])
        _ ≤ L * (L * L ^ n) := by gcongr
        _ = L * L ^ (n + 1) := by ring
  have hcau : CauchySeq y := by
    refine cauchySeq_of_le_geometric L L hl1 fun n => ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact hstep n
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete hcau
  have htG : t ∈ G := hGc.mem_of_tendsto ht (Eventually.of_forall hyG)
  have htq : t ^ q = t := by
    have hA : Tendsto (fun n => y (n + 1)) atTop (𝓝 t) := (tendsto_add_atTop_iff_nat 1).2 ht
    have hB : Tendsto (fun n => y (n + 1)) atTop (𝓝 (t ^ q)) := by
      simp only [hys]
      exact ht.pow q
    exact tendsto_nhds_unique hB hA
  have hball : ∀ n, y n ∈ Metric.closedBall x L := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    induction n with
    | zero => simp [y, hl0.le]
    | succ n ih =>
      have : y (n + 1) - x = (y (n + 1) - y n) + (y n - x) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((hstep n).trans (mul_le_of_le_one_right hl0.le (pow_le_one₀ hl0.le hl1.le))) ih)
  have htb := Metric.isClosed_closedBall.mem_of_tendsto ht (Eventually.of_forall hball)
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at htb
  exact ⟨t, htG, mem_Kur_of_pow_eq hN htq, htb⟩
end GlobalTheory.SubKur
