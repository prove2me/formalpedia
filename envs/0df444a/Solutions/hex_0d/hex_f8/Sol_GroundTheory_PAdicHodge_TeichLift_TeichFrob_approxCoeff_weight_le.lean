-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.approxCoeff_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:35.965808+00:00
-- url     : https://prove2.me/submissions/b7af825b-0fe7-4de3-8bf7-bd0f497c1389

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Theorems.hex_dd.hex_53.Thm_GroundTheory_PAdicHodge_norm_le_of_root
import Theorems.hex_37.hex_07.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_zcoeff_mono
import Theorems.hex_53.hex_58.Thm_GroundTheory_PAdicHodge_TeichLift_finSum_gaussNorm_le
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_ec.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_approx_eq_finSum
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
variable {F}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {w : Γ} {r : ℕ → L → L}
    (hr : ∀ n e, T.red F.u ^ n * r n e ^ p ^ F.a - T.red w * r n e + e = 0)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hw : ConvergesAt (T.zcoeff w) ρ) {Y : ℝ} (hY : 0 ≤ Y)
    (hW : gaussNorm (T.zcoeff w) ρ ≤ Y ^ (p ^ F.a - 1)) (n : ℕ) :
    ‖F.approxCoeff w r n‖ * ρ ^ n ≤ Y := by
  have hq := F.two_le_q ha
  set q := p ^ F.a with hqdef
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨hs, hsY⟩ := T.finSum_gaussNorm_le hρ0 hρ1 (F.approxCoeff w r) hY n ih
  rw [← F.approx_eq_finSum] at hs hsY
  set s := F.approx w r n
  set σ := ρ ^ q
  have hσ0 : 0 < σ := pow_pos hρ0 _
  have hσ1 : σ < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hσρ : σ ≤ ρ := pow_le_of_le_one hρ0.le hρ1.le (by omega)
  obtain ⟨hφ, hφn⟩ := F.gaussNorm_zcoeff_map hρ0 hρ1 hs
  have hwσ : ConvergesAt (T.zcoeff w) σ := convergesAt_of_le (T.zcoeff_neg_exists w) hw hσ0 hσρ
  have hsσ : ConvergesAt (T.zcoeff s) σ := convergesAt_of_le (T.zcoeff_neg_exists s) hs hσ0 hσρ
  have hws := T.convergesAt_zcoeff_mul hσ0 hσ1 hwσ hsσ
  have hwsn : gaussNorm (T.zcoeff (w * s)) σ ≤ Y ^ q := by
    calc gaussNorm (T.zcoeff (w * s)) σ
        ≤ gaussNorm (T.zcoeff w) σ * gaussNorm (T.zcoeff s) σ :=
          T.gaussNorm_zcoeff_mul_le hσ0 hσ1.le hwσ hsσ
      _ ≤ Y ^ (q - 1) * Y :=
          mul_le_mul ((T.gaussNorm_zcoeff_mono hσ0 hσρ hw).trans hW)
            ((T.gaussNorm_zcoeff_mono hσ0 hσρ hs).trans hsY) (gaussNorm_nonneg hσ0)
            (pow_nonneg hY _)
      _ = Y ^ q := by rw [← pow_succ]; congr 1; omega
  have hneg := T.convergesAt_zcoeff_neg hσ0 hσ1 hws
  have hG : gaussNorm (T.zcoeff (F.φ s - w * s)) σ ≤ Y ^ q := by
    rw [sub_eq_add_neg]
    refine (T.gaussNorm_zcoeff_add_le hσ0 hσ1.le hφ hneg).trans (max_le ?_ ?_)
    · rw [hφn]; exact pow_le_pow_left₀ (gaussNorm_nonneg hρ0) hsY _
    · exact (T.gaussNorm_zcoeff_neg_le hσ0 hσ1.le hws).trans hwsn
  have hconv : ConvergesAt (T.zcoeff (F.φ s - w * s)) σ := by
    rw [sub_eq_add_neg]; exact T.convergesAt_zcoeff_add hσ0 hσ1 hφ hneg
  set e := T.coeff (F.φ s - w * s) n
  have hen : ‖e‖ * σ ^ n ≤ Y ^ q := by
    have := T.weight_natCast_le hconv n; rw [zpow_natCast] at this; exact this.trans hG
  have hρn0 : 0 < ρ ^ n := pow_pos hρ0 n
  have hρn1 : ρ ^ n ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  set Y' := Y / ρ ^ n
  have hYY' : Y ≤ Y' := (le_div_iff₀ hρn0).2 (mul_le_of_le_one_right hY hρn1)
  have hY' : 0 ≤ Y' := hY.trans hYY'
  have he' : ‖e‖ ≤ Y' ^ q := by
    rw [div_pow, le_div_iff₀ (pow_pos hρn0 _), ← pow_mul, mul_comm n q, pow_mul]
    exact hen
  have hb : ‖T.red w‖ ≤ Y' ^ (q - 1) := by
    have h0 := T.weight_natCast_le hw 0
    simp only [Nat.cast_zero, zpow_zero, mul_one, coeff_zero] at h0
    exact h0.trans (hW.trans (pow_le_pow_left₀ hY hYY' _))
  have hc : ‖T.red F.u ^ n‖ = 1 := by rw [norm_pow, F.norm_red_u, one_pow]
  have ht := norm_le_of_root hq hc (hr n e) hY' he' hb
  calc ‖F.approxCoeff w r n‖ * ρ ^ n ≤ Y' * ρ ^ n := mul_le_mul_of_nonneg_right ht hρn0.le
    _ = Y := div_mul_cancel₀ Y hρn0.ne'
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
