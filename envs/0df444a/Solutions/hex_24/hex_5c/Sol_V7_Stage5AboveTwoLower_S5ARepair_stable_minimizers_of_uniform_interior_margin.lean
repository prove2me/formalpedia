-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.stable_minimizers_of_uniform_interior_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:37:32.950085+00:00
-- url     : https://prove2.me/submissions/8f22081b-ce7a-4877-8344-ca37a4048bf2

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Theorems.hex_61.hex_42.Thm_O3_Stage2RouteC_lpNorm_eq_piLpNorm
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right


section
set_option autoImplicit true
namespace V7.Stage5AboveTwoLower.S5ARepair
private lemma lpNorm_add_le {p : ℝ} (hp : 1 ≤ p) (u v : Point d) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  let e : ENNReal := ENNReal.ofReal p
  let _ : Fact (1 ≤ e) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have h := norm_add_le (WithLp.toLp e u : PiLp e (fun _ : Fin d ↦ ℝ))
    (WithLp.toLp e v)
  change O3.lpNorm p (u + v) ≤ O3.lpNorm p u + O3.lpNorm p v
  rw [O3.Stage2RouteC.lpNorm_eq_piLpNorm hp,
    O3.Stage2RouteC.lpNorm_eq_piLpNorm hp,
    O3.Stage2RouteC.lpNorm_eq_piLpNorm hp]
  simpa using h
end V7.Stage5AboveTwoLower.S5ARepair
end

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {chi eta : ℝ}
    {ell₁ ell₂ : Point d → ℝ} {x : Point d}
    (hp : 1 ≤ p) (_heta : 0 < eta)
    (hnear : ∀ᶠ y in nhds x, lpNorm p (y - x) < eta)
    (hmargin : ∀ᶠ y in nhds x, ∃ v₁ v₂ : Point d,
      IsInfimalMinimizer kernel chi ell₁ y v₁ ∧
      IsInfimalMinimizer kernel chi ell₂ y v₂ ∧
      lpNorm p v₁ ≤ chi - eta ∧ lpNorm p v₂ ≤ chi - eta) :
    ∀ᶠ y in nhds x, ∃ v₁ v₂ : Point d,
      IsInfimalMinimizer kernel chi ell₁ y v₁ ∧
      IsInfimalMinimizer kernel chi ell₂ y v₂ ∧
      lpNorm p (y + v₁ - x) ≤ chi ∧
      lpNorm p (y + v₂ - x) ≤ chi := by
  filter_upwards [hnear, hmargin] with y hy hmins
  rcases hmins with ⟨v₁, v₂, hmin₁, hmin₂, hv₁, hv₂⟩
  refine ⟨v₁, v₂, hmin₁, hmin₂, ?_, ?_⟩
  · have htri := lpNorm_add_le hp (y - x) v₁
    have hid : y + v₁ - x = (y - x) + v₁ := by abel
    rw [hid]
    linarith
  · have htri := lpNorm_add_le hp (y - x) v₂
    have hid : y + v₂ - x = (y - x) + v₂ := by abel
    rw [hid]
    linarith
end V7.Stage5AboveTwoLower.S5ARepair
