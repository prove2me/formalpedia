-- Prove2me | solution 1 for OnlineWass.plan_price_bound
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:33:34.24999+00:00
-- url     : https://prove2.me/submissions/b58acc94-7f6b-4524-a9eb-b19a0cb5c512

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_d7.hex_52.Def_OnlineWass_IsFluidPlan

open MeasureTheory

namespace OnlineWassPortPlanPrice

open OnlineWass

private lemma g_eq_zero_of_phat_gt_q {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hf0 : ∀ θ, 0 ≤ M.f 0 θ)
    {p : Fin m → ℝ} (hp : 0 ≤ p) {x : Fin k → ℝ} (hx : x ∈ M.X) (θ : Θ)
    (hmax : IsMaxOn (fun y => M.lagrangian p y θ) M.X x) {i : Fin m} (hpi : q < p i) :
    M.g x θ i = 0 := by
  have hge0 : 0 ≤ M.g x θ i := hA.g_nonneg x hx θ i
  rcases eq_or_lt_of_le hge0 with hzero | hpos
  · exact hzero.symm
  · exfalso
    have hlag0 : M.lagrangian p 0 θ ≤ M.lagrangian p x θ := hmax hA.zero_mem
    have h0_eq : M.lagrangian p 0 θ = M.f 0 θ := by simp [Model.lagrangian, hA.g_zero]
    rw [h0_eq] at hlag0
    have hfq : M.f x θ ≤ q * M.g x θ i := hA.f_le_q_mul_g x hx θ i hpos
    have hsum_ge : p i * M.g x θ i ≤ ∑ j, p j * M.g x θ j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hp j) (hA.g_nonneg x hx θ j)) (Finset.mem_univ i)
    have hstrict : q * M.g x θ i < p i * M.g x θ i := mul_lt_mul_of_pos_right hpi hpos
    unfold Model.lagrangian at hlag0
    linarith [hf0 θ]

end OnlineWassPortPlanPrice

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (c : Fin m → ℝ) (_hc : 0 ≤ c)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    (phat : Fin m → ℝ) (xhat : Θ → Fin k → ℝ) (hplan : IsFluidPlan M c Phat phat xhat) :
    IsFluidPlan M c Phat (fun i => min (phat i) q) xhat ∧
      ((∀ i, 0 < c i) → ∀ i, phat i ≤ q) := by
  have hg_zero_gt : ∀ i : Fin m, q < phat i → ∀ θ : Θ, M.g (xhat θ) θ i = 0 := fun i hgt θ =>
    OnlineWassPortPlanPrice.g_eq_zero_of_phat_gt_q M q hA hf0 hplan.phat_nonneg (hplan.xhat_mem θ) θ
      (hplan.isMaxOn θ) hgt
  have hgamma_zero : ∀ i : Fin m, q < phat i → ∀ t : Fin T, gammaHat M Phat xhat t i = 0 := fun i hgt t => by
    unfold gammaHat
    simp [hg_zero_gt i hgt]
  have hslack_each : ∀ i : Fin m, phat i * (c i - ∑ t, gammaHat M Phat xhat t i) = 0 := by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ phat i * (c i - ∑ t, gammaHat M Phat xhat t i) := fun i _ =>
      mul_nonneg (hplan.phat_nonneg i) (sub_nonneg.mpr (hplan.budget_le i))
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hplan.slackness
    exact fun i => h0 i (Finset.mem_univ i)
  have hci_zero_of_gt : ∀ i : Fin m, q < phat i → c i = 0 := fun i hgt => by
    have hs := hslack_each i
    simp only [hgamma_zero i hgt, Finset.sum_const_zero, sub_zero] at hs
    have hpos : 0 < phat i := lt_trans hA.q_pos hgt
    exact (mul_eq_zero.mp hs).resolve_left hpos.ne'
  constructor
  · refine
      { phat_nonneg := fun i => le_min (hplan.phat_nonneg i) hA.q_pos.le
        measurable_xhat := hplan.measurable_xhat
        xhat_mem := hplan.xhat_mem
        isMaxOn := fun θ x hx => ?_
        budget_le := hplan.budget_le
        slackness := ?_ }
    · -- Show `M.lagrangian (min phat q) x θ ≤ M.lagrangian (min phat q) (xhat θ) θ`.
      change M.lagrangian (fun i => min (phat i) q) x θ ≤ M.lagrangian (fun i => min (phat i) q) (xhat θ) θ
      have hlag_xhat : M.lagrangian (fun i => min (phat i) q) (xhat θ) θ =
          M.lagrangian phat (xhat θ) θ := by
        unfold Model.lagrangian
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rcases le_or_gt (phat i) q with hle | hgt
        · rw [min_eq_left hle]
        · rw [hg_zero_gt i hgt θ, mul_zero, mul_zero]
      have hlag_xhat_nn : 0 ≤ M.lagrangian phat (xhat θ) θ := by
        have h0 : M.lagrangian phat 0 θ ≤ M.lagrangian phat (xhat θ) θ := hplan.isMaxOn θ hA.zero_mem
        have h0_eq : M.lagrangian phat 0 θ = M.f 0 θ := by simp [Model.lagrangian, hA.g_zero]
        linarith [hf0 θ]
      rw [hlag_xhat]
      by_cases hex : ∃ i : Fin m, q < phat i ∧ 0 < M.g x θ i
      · rcases hex with ⟨i₀, hgt, hpos⟩
        have hmin_eq : min (phat i₀) q = q := min_eq_right hgt.le
        have hfq : M.f x θ ≤ q * M.g x θ i₀ := hA.f_le_q_mul_g x hx θ i₀ hpos
        have hsum_ge : q * M.g x θ i₀ ≤ ∑ j, min (phat j) q * M.g x θ j := by
          have h1 := Finset.single_le_sum (f := fun j => min (phat j) q * M.g x θ j)
            (fun j _ => mul_nonneg (le_min (hplan.phat_nonneg j) hA.q_pos.le) (hA.g_nonneg x hx θ j))
            (Finset.mem_univ i₀)
          rwa [hmin_eq] at h1
        have hle0 : M.lagrangian (fun i => min (phat i) q) x θ ≤ 0 := by
          unfold Model.lagrangian; dsimp only; linarith
        exact hle0.trans hlag_xhat_nn
      · push Not at hex
        have hlag_x : M.lagrangian (fun i => min (phat i) q) x θ = M.lagrangian phat x θ := by
          unfold Model.lagrangian
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only
          rcases le_or_gt (phat i) q with hle | hgt
          · rw [min_eq_left hle]
          · have hg0 : M.g x θ i = 0 :=
              le_antisymm (hex i hgt) (hA.g_nonneg x hx θ i)
            rw [hg0, mul_zero, mul_zero]
        rw [hlag_x]
        exact hplan.isMaxOn θ hx
    · refine Finset.sum_eq_zero fun i _ => ?_
      rcases le_or_gt (phat i) q with hle | hgt
      · rw [min_eq_left hle]; exact hslack_each i
      · simp [hci_zero_of_gt i hgt, hgamma_zero i hgt]
  · intro hc_pos i
    by_contra hgt; push Not at hgt
    exact (hc_pos i).ne' (hci_zero_of_gt i hgt)
