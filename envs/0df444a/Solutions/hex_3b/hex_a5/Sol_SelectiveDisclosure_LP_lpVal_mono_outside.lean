-- Prove2me | solution 1 for SelectiveDisclosure.LP.lpVal_mono_outside
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:52:47.089242+00:00
-- url     : https://prove2.me/submissions/0a839d6c-094b-4a23-951f-09e28860e085

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SelectiveDisclosure

namespace LP

namespace LPMono

variable {Θ A : Type*} [Fintype Θ] [Fintype A]
variable (E : Environment Θ A)

theorem continuous_lpObj (v : ℝ) : Continuous (lpObj E v) := by
  unfold lpObj; fun_prop

theorem lpObj_add (v : ℝ) (J J' : Θ → Option A → ℝ) :
    lpObj E v (J + J') = lpObj E v J + lpObj E v J' := by
  unfold lpObj; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem lpObj_smul (v c : ℝ) (J : Θ → Option A → ℝ) : lpObj E v (c • J) = c * lpObj E v J := by
  unfold lpObj; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext; congr 1
  ext; ring

theorem isClosed_jointSet (b : Θ → ℝ) : IsClosed (jointSet E b) := by
  have h1 : IsClosed {J : Θ → Option A → ℝ | ∀ θ o, 0 ≤ J θ o} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_iInter fun o =>
      isClosed_le continuous_const ((continuous_apply o).comp (continuous_apply θ))
  have h2 : IsClosed {J : Θ → Option A → ℝ | ∀ θ, ∑ o, J θ o = b θ} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun θ => isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {J : Θ → Option A → ℝ | Obedient E J} := by
    simp only [Obedient, Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun a' => isClosed_le continuous_const
      (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem jointSet_bound {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) (θ : Θ)
    (o : Option A) : J θ o ≤ b θ := by
  rw [← hJ.2.1 θ]
  exact Finset.single_le_sum (fun o _ => hJ.1 θ o) (Finset.mem_univ o)

theorem isCompact_jointSet (b : Θ → ℝ) : IsCompact (jointSet E b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_jointSet E b) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ θ, |b θ|, fun J hJ => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun θ => ?_
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun θ _ => abs_nonneg _)).2 fun o => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hJ.1 θ o)]
  exact (jointSet_bound E hJ θ o).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun θ => |b θ|) (fun θ _ => abs_nonneg _) (Finset.mem_univ θ)))

/-- the all-conceal joint -/
def concealJ (b : Θ → ℝ) : Θ → Option A → ℝ := fun θ o => if o = none then b θ else 0

theorem concealJ_mem {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) : concealJ b ∈ jointSet E b := by
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · unfold concealJ; split_ifs; exact hb θ; exact le_refl _
  · simp [concealJ]
  · simp [concealJ]

theorem convex_jointSet (b : Θ → ℝ) : Convex ℝ (jointSet E b) := by
  intro J hJ J' hJ' c d hc hd hcd
  refine ⟨fun θ o => ?_, fun θ => ?_, fun a a' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hc (hJ.1 θ o)) (mul_nonneg hd (hJ'.1 θ o))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hJ.2.1 θ, hJ'.2.1 θ]
    rw [← add_mul, hcd, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have h1 := hJ.2.2 a a'
    have h2 := hJ'.2.2 a a'
    have e1 : ∑ θ, c * J θ (some a) * (E.ur θ a - E.ur θ a') =
        c * ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    have e2 : ∑ θ, d * J' θ (some a) * (E.ur θ a - E.ur θ a') =
        d * ∑ θ, J' θ (some a) * (E.ur θ a - E.ur θ a') := by
      rw [Finset.mul_sum]; congr 1; ext; ring
    rw [e1, e2]
    exact add_nonneg (mul_nonneg hc h1) (mul_nonneg hd h2)

theorem bddAbove_lpObj (v : ℝ) (b : Θ → ℝ) : BddAbove (lpObj E v '' jointSet E b) :=
  ((isCompact_jointSet E b).image (continuous_lpObj E v)).isBounded.bddAbove

theorem le_lpVal {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ jointSet E b) :
    lpObj E v J ≤ lpVal E v b :=
  le_csSup (bddAbove_lpObj E v b) ⟨J, hJ, rfl⟩

theorem lpVal_mono {v v' : ℝ} (hv : v ≤ v') {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    lpVal E v b ≤ lpVal E v' b := by
  refine csSup_le ⟨_, _, concealJ_mem E hb, rfl⟩ ?_
  rintro _ ⟨J, hJ, rfl⟩
  refine le_trans ?_ (le_lpVal E hJ)
  unfold lpObj
  refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun o _ => ?_
  cases o with
  | none => exact mul_le_mul_of_nonneg_left hv (hJ.1 θ none)
  | some a => exact le_rfl

end LPMono

end LP

end SelectiveDisclosure

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [Fintype A] (E : Environment Θ A) {v v' : ℝ}
    (hv : v ≤ v') {b : Θ → ℝ} (hb : ∀ θ, 0 ≤ b θ) :
    LP.lpVal E v b ≤ LP.lpVal E v' b :=
  LP.LPMono.lpVal_mono E hv hb
