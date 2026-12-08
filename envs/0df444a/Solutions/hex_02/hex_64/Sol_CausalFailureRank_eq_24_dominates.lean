-- Prove2me | solution 1 for CausalFailureRank.eq_24_dominates
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T15:49:12.662188+00:00
-- url     : https://prove2.me/submissions/3a2d1ea9-820d-4108-9fc9-5e5c0801fcf2

import Definitions.hex_35.hex_10.Def_CausalFailureRank_Qanalytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic
import Mathlib.Probability.ProbabilityMassFunction.Basic

section

open scoped ENNReal Classical
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeQuotaPK
variable {N q : ℕ}

theorem certificate_log_bounds (i : Fin N) {δ : ℝ} (hδ : 0 < δ) :
    bmax N δ ≤ (Edelta N δ : ℝ) ∧ Real.log (2 * N / δ) ≤ (Edelta N δ : ℝ) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt))
  have hc : (1 : ℝ) ≤ CN N := by
    unfold CN
    have H : (1 : ℝ) ≤ 2 ^ (N+1) := one_le_pow₀ (by norm_num)
    linarith
  have hcp : 0 < CN N := zero_lt_one.trans_le hc
  have hp : (0 : ℝ) < 2 * N * CN N / δ := by positivity
  have he : 2 * N * CN N / δ ≤ (2 : ℝ) ^ Edelta N δ :=
    (Nat.find_spec (exists_two_pow (2 * N * CN N / δ))).2
  have hlog2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at H
    exact H
  have hb : Real.log (2 * N * CN N / δ) ≤ (Edelta N δ : ℝ) := by
    calc
      _ ≤ Real.log ((2 : ℝ)^Edelta N δ) := Real.log_le_log hp he
      _ = (Edelta N δ : ℝ) * Real.log 2 := Real.log_pow _ _
      _ ≤ (Edelta N δ : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = _ := mul_one _
  constructor
  · apply (Real.log_le_log (div_pos (lt_of_lt_of_le zero_lt_one hc) hδ) ?_).trans hb
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith
  · apply (Real.log_le_log (by positivity) ?_).trans hb
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith

theorem Mbound_nonneg (I : Instance N q) (i : Fin N) : 0 ≤ Mbound I i := by
  obtain ⟨y,hy⟩ := (I.P i false).support_nonempty
  let f (z : I.α i) := |Real.log ((I.P i true z).toReal / (I.P i false z).toReal)|
  change 0 ≤ iSup f
  exact (abs_nonneg _).trans (le_ciSup (Set.finite_range f).bddAbove y)

theorem certificate_quota_from_divergence (I : Instance N q) (δ : ℝ) (hδ : 0 < δ)
    (Mbar Lbar : Fin N → ℕ) (hM : ∀ i, Mbound I i ≤ Mbar i)
    (hL : ∀ i, Lbound I i ≤ Lbar i) (i : Fin N)
    (hlo : 0 < dLow I i) (hdiv : dLow I i ≤ dmin I i) :
    Qanalytic I δ i ≤ Qhat I δ Mbar Lbar i := by
  obtain ⟨ha,hb⟩ := certificate_log_bounds i hδ
  have hd : 0 < dmin I i := hlo.trans_le hdiv
  have hi : 0 ≤ Mbound I i := Mbound_nonneg I i
  have e : (0 : ℝ) ≤ Edelta N δ := by positivity
  unfold Qanalytic Qhat
  apply Nat.ceil_mono
  apply max_le_max
  · calc
      _ ≤ 2 * ((Edelta N δ : ℝ) + Lbar i) / dmin I i := by
        exact div_le_div_of_nonneg_right (by gcongr; exact hL i) hd.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlo hdiv
  · calc
      _ ≤ (8 * Mbound I i ^ 2 / dmin I i ^ 2) * (Edelta N δ : ℝ) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (8 * Mbound I i ^ 2 * Edelta N δ) / dmin I i ^ 2 := by ring
      _ ≤ (8 * (Mbar i : ℝ) ^ 2 * Edelta N δ) / dmin I i ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        have H : Mbound I i ^ 2 ≤ (Mbar i : ℝ)^2 := pow_le_pow_left₀ hi (hM i) 2
        gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlo)
        (pow_le_pow_left₀ hlo.le hdiv 2)

end NativeQuotaPK
end CausalFailureRank

end

section

open scoped BigOperators
open Set
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeQuotaPK

theorem finite_log_sum_lower {α : Type*} (S : Finset α) (a b : α → ℝ)
    (hS : S.Nonempty) (ha : ∀ i ∈ S, 0 < a i) (hb : ∀ i ∈ S, 0 < b i) :
    (∑ i ∈ S,a i) * Real.log ((∑ i ∈ S,a i) / (∑ i ∈ S,b i)) ≤
      ∑ i ∈ S, a i * Real.log (a i / b i) := by
  let A := ∑ i ∈ S,a i
  let B := ∑ i ∈ S,b i
  have hA : 0 < A := Finset.sum_pos ha hS
  have hB : 0 < B := Finset.sum_pos hb hS
  have one (i) (hi : i ∈ S) :
      a i * Real.log (A/B) + (a i - (A/B) * b i) ≤ a i * Real.log (a i / b i) := by
    have H := Real.log_le_sub_one_of_pos
      (div_pos (div_pos hA hB) (div_pos (ha i hi) (hb i hi)))
    rw [Real.log_div (div_ne_zero hA.ne' hB.ne') (div_ne_zero (ha i hi).ne' (hb i hi).ne')] at H
    have E : a i * ((A/B)/(a i/b i) - 1) = (A/B) * b i - a i := by
      field_simp [(ha i hi).ne',(hb i hi).ne',hB.ne']
      <;> ring
    have L := mul_le_mul_of_nonneg_left H (ha i hi).le
    rw [E,mul_sub] at L
    linarith
  have H := Finset.sum_le_sum one
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum] at H
  change A * Real.log (A/B) + (A - A/B * B) ≤ _ at H
  rw [div_mul_cancel₀ _ hB.ne',sub_self,add_zero] at H
  exact H

theorem bernoulli_pinsker (a b : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hb' : b < 1) :
    2 * (a-b)^2 ≤ a * Real.log (a/b) + (1-a) * Real.log ((1-a)/(1-b)) := by
  let f (x : ℝ) := a * (Real.log a - Real.log x) +
    (1-a) * (Real.log (1-a) - Real.log (1-x)) - 2*(a-x)^2
  have H (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      HasDerivAt f ((x-a) * ((x*(1-x))⁻¹ - 4)) x := by
    have h₁ := (hasDerivAt_id x).log hx.ne'
    have h₂ := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
      (sub_ne_zero.mpr hx'.ne')
    have h₃ := (((hasDerivAt_const x a).sub (hasDerivAt_id x)).pow 2).const_mul 2
    have L := ((hasDerivAt_const x (Real.log a)).sub h₁).const_mul a
    have R := ((hasDerivAt_const x (Real.log (1-a))).sub h₂).const_mul (1-a)
    convert ((L.add R).sub h₃) using 1
    all_goals first | rfl | (dsimp; field_simp [hx.ne',sub_ne_zero.mpr hx'.ne'] <;> ring)
  have coef_nonneg (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      0 ≤ (x*(1-x))⁻¹ - 4 := by
    have hp : 0 < x*(1-x) := mul_pos hx (sub_pos.mpr hx')
    rw [sub_nonneg,← one_div,le_div_iff₀ hp]
    nlinarith [sq_nonneg (x - 1/2)]
  have C : f a = 0 := by simp [f]
  have F : 0 ≤ f b := by
    by_cases hab : a ≤ b
    · have hcont : ContinuousOn f (Icc a b) := fun x hx =>
        (H x (ha.trans_le hx.1) (hx.2.trans_lt hb')).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun x hx =>
        let h := interior_subset hx
        (H x (ha.trans_le h.1) (h.2.trans_lt hb')).differentiableAt.differentiableWithinAt
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff (by
        intro x hx
        have h : x ∈ Icc a b := interior_subset hx
        have hp := ha.trans_le h.1
        have hp' := h.2.trans_lt hb'
        rw [(H x hp hp').deriv]
        exact mul_nonneg (sub_nonneg.mpr h.1) (coef_nonneg x hp hp'))
      exact C ▸ hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
    · have hba := le_of_lt (lt_of_not_ge hab)
      have hcont : ContinuousOn f (Icc b a) := fun x hx =>
        (H x (hb.trans_le hx.1) (hx.2.trans_lt ha')).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ f (interior (Icc b a)) := fun x hx =>
        let h := interior_subset hx
        (H x (hb.trans_le h.1) (h.2.trans_lt ha')).differentiableAt.differentiableWithinAt
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc b a) hcont hdiff (by
        intro x hx
        have h : x ∈ Icc b a := interior_subset hx
        have hp := hb.trans_le h.1
        have hp' := h.2.trans_lt ha'
        rw [(H x hp hp').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (coef_nonneg x hp hp'))
      exact C ▸ hanti ⟨le_rfl,hba⟩ ⟨hba,le_rfl⟩ hba
  unfold f at F
  rw [Real.log_div ha.ne' hb.ne', Real.log_div (sub_ne_zero.mpr ha'.ne') (sub_ne_zero.mpr hb'.ne')]
  linarith

end NativeQuotaPK
end CausalFailureRank

end

section

open scoped ENNReal Classical BigOperators
set_option autoImplicit false

namespace CausalFailureRank
namespace NativeQuotaPK

theorem finite_pinsker_positive {α : Type*} [Fintype α] (a b : α → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ha1 : ∑ i, a i = 1) (hb1 : ∑ i, b i = 1) (hne : a ≠ b) :
    0 < (1/2) * ∑ i, |a i - b i| ∧
    2 * ((1/2) * ∑ i, |a i - b i|)^2 ≤ ∑ i, a i * Real.log (a i / b i) := by
  let S := Finset.univ.filter fun i => b i < a i
  let T := Finset.univ.filter fun i => ¬ b i < a i
  let A := ∑ i ∈ S, a i
  let B := ∑ i ∈ S, b i
  have E (f : α → ℝ) : (∑ i ∈ S, f i) + (∑ i ∈ T, f i) = ∑ i, f i := by
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α => b i < a i) f
  have P (i) : i ∈ S ↔ b i < a i := by simp [S]
  have Q (i) : i ∈ T ↔ a i ≤ b i := by simp [T,not_lt]
  have hS : S.Nonempty := by
    by_contra hn
    have H (i) : a i ≤ b i := le_of_not_gt (fun hi => hn ⟨i,(P i).mpr hi⟩)
    have hstrict : ∃ i, a i < b i := by
      by_contra h'
      exact hne (funext fun i => (H i).antisymm (le_of_not_gt fun h => h' ⟨i,h⟩))
    obtain ⟨i,hi⟩ := hstrict
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => H j) ⟨i,Finset.mem_univ _,hi⟩
    rw [ha1,hb1] at hh
    exact (lt_irrefl _ hh)
  have hT : T.Nonempty := by
    by_contra hn
    have H (i) : b i < a i := lt_of_not_ge (fun hi => hn ⟨i,(Q i).mpr hi⟩)
    obtain ⟨i,hi⟩ := hS
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => (H j).le) ⟨i,Finset.mem_univ _,H i⟩
    rw [ha1,hb1] at hh
    exact (lt_irrefl _ hh)
  have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) hS
  have hB : 0 < B := Finset.sum_pos (fun i _ => hb i) hS
  have Ea : (∑ i ∈ T, a i) = 1 - A := by have H := E a; rw [ha1] at H; simpa [A] using eq_sub_of_add_eq' H
  have Eb : (∑ i ∈ T, b i) = 1 - B := by have H := E b; rw [hb1] at H; simpa [B] using eq_sub_of_add_eq' H
  have hA' : A < 1 := by
    have H := Finset.sum_pos (fun i (_ : i ∈ T) => ha i) hT
    linarith
  have hB' : B < 1 := by
    have H := Finset.sum_pos (fun i (_ : i ∈ T) => hb i) hT
    linarith
  have Habs : (1/2) * ∑ i, |a i - b i| = A - B := by
    rw [← E (fun i => |a i - b i|)]
    have HS : (∑ i ∈ S, |a i-b i|) = A-B := by
      change _ = (∑ i ∈ S, a i)-(∑ i ∈ S, b i)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (sub_nonneg.mpr (P i |>.mp hi).le)
    have HT : (∑ i ∈ T, |a i-b i|) = A-B := by
      calc
        _ = ∑ i ∈ T, (b i - a i) := Finset.sum_congr rfl fun i hi => by
          rw [abs_of_nonpos (sub_nonpos.mpr ((Q i).mp hi)),neg_sub]
        _ = A-B := by rw [Finset.sum_sub_distrib,Ea,Eb]; ring
    rw [HS,HT]
    ring
  rw [Habs]
  constructor
  · have H := Finset.sum_pos (fun i (hi : i ∈ S) => sub_pos.mpr ((P i).mp hi)) hS
    rwa [Finset.sum_sub_distrib] at H
  · have h₁ := finite_log_sum_lower S a b hS (fun i _ => ha i) (fun i _ => hb i)
    have h₂ := finite_log_sum_lower T a b hT (fun i _ => ha i) (fun i _ => hb i)
    rw [Ea,Eb] at h₂
    change A * Real.log (A/B) ≤ _ at h₁
    exact (bernoulli_pinsker A B hA hA' hB hB').trans
      ((add_le_add h₁ h₂).trans_eq (E (fun i => a i * Real.log (a i/b i))))

theorem pmf_toReal_sum {α : Type*} [Fintype α] (p : PMF α) :
    (∑ i, (p i).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun i _ => p.apply_ne_top i)]
  have E : (∑ i, p i) = 1 := (tsum_fintype (f := fun i : α => p i)).symm.trans p.tsum_coe
  rw [E,ENNReal.toReal_one]

theorem dLow_pos_le_dmin {N q : ℕ} (I : Instance N q) (i : Fin N) :
    0 < dLow I i ∧ dLow I i ≤ dmin I i := by
  let a (y : I.α i) := (I.P i false y).toReal
  let b (y : I.α i) := (I.P i true y).toReal
  have ha (j) : 0 < a j := ENNReal.toReal_pos (I.P_support i false j) ((I.P i false).apply_ne_top j)
  have hb (j) : 0 < b j := ENNReal.toReal_pos (I.P_support i true j) ((I.P i true).apply_ne_top j)
  have ha' : ∑ j, a j = 1 := pmf_toReal_sum (I.P i false)
  have hb' : ∑ j, b j = 1 := pmf_toReal_sum (I.P i true)
  have e : a ≠ b := by
    intro he
    apply I.P_ne i
    ext j
    have H := congrFun he j
    change (I.P i false j).toReal = (I.P i true j).toReal at H
    rw [← ENNReal.ofReal_toReal ((I.P i false).apply_ne_top j),
      ← ENNReal.ofReal_toReal ((I.P i true).apply_ne_top j),H]
  obtain ⟨hp,hf⟩ := finite_pinsker_positive a b ha hb ha' hb' e
  have ht := (finite_pinsker_positive b a hb ha hb' ha' e.symm).2
  simp_rw [abs_sub_comm (b _) (a _)] at ht
  change 0 < 2 * ((1/2) * ∑ j, |a j - b j|)^2 ∧
    2 * ((1/2) * ∑ j, |a j - b j|)^2 ≤ min _ _
  exact ⟨mul_pos (by norm_num) (sq_pos_of_pos hp),le_min hf ht⟩

end NativeQuotaPK
end CausalFailureRank

end

section
open MeasureTheory CausalFailureRank
open scoped ENNReal Classical
set_option autoImplicit false
variable {N q : ℕ}
theorem solution (I : Instance N q) (δ : ℝ) (hδ : 0 < δ) (Mbar Lbar : Fin N → ℕ)
    (hM : ∀ i, Mbound I i ≤ Mbar i) (hL : ∀ i, Lbound I i ≤ Lbar i) (i : Fin N) :
    Qanalytic I δ i ≤ Qhat I δ Mbar Lbar i := by
  obtain ⟨hl,hd⟩ := NativeQuotaPK.dLow_pos_le_dmin I i
  exact NativeQuotaPK.certificate_quota_from_divergence I δ hδ Mbar Lbar hM hL i hl hd
end
