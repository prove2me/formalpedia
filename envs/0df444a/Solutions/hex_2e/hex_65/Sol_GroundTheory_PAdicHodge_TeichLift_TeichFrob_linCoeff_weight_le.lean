-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.linCoeff_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:51.555815+00:00
-- url     : https://prove2.me/submissions/256206fb-3f5f-4ce0-8859-470f3a5d913b

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Theorems.hex_bb.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_linApprox_eq_finSum
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_53.hex_58.Thm_GroundTheory_PAdicHodge_TeichLift_finSum_gaussNorm_le
import Theorems.hex_37.hex_07.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_zcoeff_mono
import Theorems.hex_dd.hex_53.Thm_GroundTheory_PAdicHodge_norm_le_of_root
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {F : T.TeichFrob}
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (ha : 0 < F.a) {α γ y : Γ} (hα : α ∈ T.int) {r : ℕ → L → L}
    (hr : ∀ n e, T.red α * T.red F.u ^ n * r n e ^ p ^ F.a - T.red γ * r n e + e = 0)
    (hα1 : ‖T.red α‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hγ : ConvergesAt (T.zcoeff γ) ρ) (hy : ConvergesAt (T.zcoeff y) ρ) {Y : ℝ} (hY : 0 ≤ Y)
    (hγY : gaussNorm (T.zcoeff γ) ρ ≤ Y ^ (p ^ F.a - 1))
    (hyY : gaussNorm (T.zcoeff y) ρ ≤ Y ^ p ^ F.a) (n : ℕ) :
    ‖F.linCoeff α γ y r n‖ * ρ ^ n ≤ Y := by
  have hq := F.two_le_q ha
  set q := p ^ F.a with hqdef
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨hs, hsY⟩ := T.finSum_gaussNorm_le hρ0 hρ1 (F.linCoeff α γ y r) hY n ih
  rw [← F.linApprox_eq_finSum] at hs hsY
  set s := F.linApprox α γ y r n
  set σ := ρ ^ q
  have hσ0 : 0 < σ := pow_pos hρ0 _
  have hσ1 : σ < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hσρ : σ ≤ ρ := pow_le_of_le_one hρ0.le hρ1.le (by omega)
  obtain ⟨hφ, hφn⟩ := F.gaussNorm_zcoeff_map hρ0 hρ1 hs
  have hασ := T.convergesAt_of_mem_int hα hσ0 hσ1
  have hαφ := T.convergesAt_zcoeff_mul hσ0 hσ1 hασ hφ
  have hαφn : gaussNorm (T.zcoeff (α * F.φ s)) σ ≤ Y ^ q := by
    calc gaussNorm (T.zcoeff (α * F.φ s)) σ
        ≤ gaussNorm (T.zcoeff α) σ * gaussNorm (T.zcoeff (F.φ s)) σ :=
          T.gaussNorm_zcoeff_mul_le hσ0 hσ1.le hασ hφ
      _ ≤ 1 * Y ^ q := by
          refine mul_le_mul (T.gaussNorm_le_one_of_mem_int hα hσ0 hσ1.le) ?_
            (gaussNorm_nonneg hσ0) zero_le_one
          rw [hφn]; exact pow_le_pow_left₀ (gaussNorm_nonneg hρ0) hsY _
      _ = Y ^ q := one_mul _
  have hγσ : ConvergesAt (T.zcoeff γ) σ := convergesAt_of_le (T.zcoeff_neg_exists γ) hγ hσ0 hσρ
  have hsσ : ConvergesAt (T.zcoeff s) σ := convergesAt_of_le (T.zcoeff_neg_exists s) hs hσ0 hσρ
  have hyσ : ConvergesAt (T.zcoeff y) σ := convergesAt_of_le (T.zcoeff_neg_exists y) hy hσ0 hσρ
  have hγs := T.convergesAt_zcoeff_mul hσ0 hσ1 hγσ hsσ
  have hγsn : gaussNorm (T.zcoeff (γ * s)) σ ≤ Y ^ q := by
    calc gaussNorm (T.zcoeff (γ * s)) σ
        ≤ gaussNorm (T.zcoeff γ) σ * gaussNorm (T.zcoeff s) σ :=
          T.gaussNorm_zcoeff_mul_le hσ0 hσ1.le hγσ hsσ
      _ ≤ Y ^ (q - 1) * Y :=
          mul_le_mul ((T.gaussNorm_zcoeff_mono hσ0 hσρ hγ).trans hγY)
            ((T.gaussNorm_zcoeff_mono hσ0 hσρ hs).trans hsY) (gaussNorm_nonneg hσ0)
            (pow_nonneg hY _)
      _ = Y ^ q := by rw [← pow_succ]; congr 1; omega
  have hyn : gaussNorm (T.zcoeff y) σ ≤ Y ^ q := (T.gaussNorm_zcoeff_mono hσ0 hσρ hy).trans hyY
  have hn1 := T.convergesAt_zcoeff_neg hσ0 hσ1 hγs
  have hn2 := T.convergesAt_zcoeff_neg hσ0 hσ1 hyσ
  have hc1 := T.convergesAt_zcoeff_add hσ0 hσ1 hαφ hn1
  have hE : α * F.φ s - γ * s - y = (α * F.φ s + -(γ * s)) + -y := by ring
  have hG : gaussNorm (T.zcoeff (α * F.φ s - γ * s - y)) σ ≤ Y ^ q := by
    rw [hE]
    refine (T.gaussNorm_zcoeff_add_le hσ0 hσ1.le hc1 hn2).trans (max_le ?_ ?_)
    · refine (T.gaussNorm_zcoeff_add_le hσ0 hσ1.le hαφ hn1).trans (max_le hαφn ?_)
      exact (T.gaussNorm_zcoeff_neg_le hσ0 hσ1.le hγs).trans hγsn
    · exact (T.gaussNorm_zcoeff_neg_le hσ0 hσ1.le hyσ).trans hyn
  have hconv : ConvergesAt (T.zcoeff (α * F.φ s - γ * s - y)) σ := by
    rw [hE]; exact T.convergesAt_zcoeff_add hσ0 hσ1 hc1 hn2
  set e := T.coeff (α * F.φ s - γ * s - y) n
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
  have hb : ‖T.red γ‖ ≤ Y' ^ (q - 1) := by
    have h0 := T.weight_natCast_le hγ 0
    simp only [Nat.cast_zero, zpow_zero, mul_one, coeff_zero] at h0
    exact h0.trans (hγY.trans (pow_le_pow_left₀ hY hYY' _))
  have hc : ‖T.red α * T.red F.u ^ n‖ = 1 := by rw [norm_mul, norm_pow, F.norm_red_u, one_pow, hα1, one_mul]
  have ht := norm_le_of_root hq hc (hr n e) hY' he' hb
  calc ‖F.linCoeff α γ y r n‖ * ρ ^ n ≤ Y' * ρ ^ n := mul_le_mul_of_nonneg_right ht hρn0.le
    _ = Y := div_mul_cancel₀ Y hρn0.ne'
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
