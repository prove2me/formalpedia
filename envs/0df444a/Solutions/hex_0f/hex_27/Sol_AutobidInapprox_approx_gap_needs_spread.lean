-- Prove2me | solution 1 for AutobidInapprox.approx_gap_needs_spread
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:01:45.685098+00:00
-- url     : https://prove2.me/submissions/3cd8df9d-99c8-437a-9f64-821d8aa8aef7

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_21.hex_90.Thm_AutobidInapprox_approx_poa_multiplier_spread

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ)
    (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) (ε : ℝ)
    (hW : 0 < I.welfare x) (hgap : (2 - ε) * I.welfare x ≤ I.welfare y) :
    ∃ i i', (1 - β) * m i' ≤ (ε + β - β * ε) * m i := by
  obtain ⟨imax, -, himax⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  obtain ⟨imin, -, himin⟩ := Finset.exists_min_image Finset.univ m Finset.univ_nonempty
  have hm1 : ∀ i, 1 ≤ m i := fun i => (heq.1 i).1
  have hmin0 : 0 < m imin := by linarith [hm1 imin]
  set κ : ℝ := m imax / m imin with hκdef
  have hk0 : 0 ≤ κ := div_nonneg (by linarith [hm1 imax]) hmin0.le
  have hκ : ∀ i i', m i ≤ κ * m i' := by
    intro i i'
    have h1 : m i ≤ m imax := himax i (Finset.mem_univ _)
    have h2 : m imin ≤ m i' := himin i' (Finset.mem_univ _)
    calc m i ≤ m imax := h1
      _ = κ * m imin := by rw [hκdef]; field_simp
      _ ≤ κ * m i' := mul_le_mul_of_nonneg_left h2 hk0
  have hpoa := approx_poa_multiplier_spread I hV β hβ0 hβ1 m x y heq hy κ hκ
  have h1b : 0 ≤ 1 - β := by linarith
  -- (1 - β) κ (2 - ε) W ≤ (1 - β) κ Wel(y) ≤ ((2 - β) κ - (1 - β)) W
  have hc : 0 ≤ (1 - β) * κ := mul_nonneg h1b hk0
  have h1 : (1 - β) * κ * ((2 - ε) * I.welfare x) ≤ ((2 - β) * κ - (1 - β)) * I.welfare x :=
    le_trans (mul_le_mul_of_nonneg_left hgap hc) hpoa
  have h2 : 0 ≤ ((ε + β - β * ε) * κ - (1 - β)) * I.welfare x := by nlinarith
  have h3 : 0 ≤ (ε + β - β * ε) * κ - (1 - β) := by
    by_contra hcon; push Not at hcon
    have := mul_neg_of_neg_of_pos hcon hW; linarith
  refine ⟨imax, imin, ?_⟩
  have hk : κ * m imin = m imax := by rw [hκdef]; field_simp
  have : (1 - β) * m imin ≤ (ε + β - β * ε) * κ * m imin :=
    mul_le_mul_of_nonneg_right (by linarith) hmin0.le
  calc (1 - β) * m imin ≤ (ε + β - β * ε) * κ * m imin := this
    _ = (ε + β - β * ε) * m imax := by rw [mul_assoc, hk]
