-- Prove2me | solution 1 for InfoCausalityGW.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:33:06.57709+00:00
-- url     : https://prove2.me/submissions/693fd8fd-b29f-416b-87d7-7790bc5c456f

import Mathlib
import Definitions.hex_1c.hex_f7.Def_InfoCausalityGW_Boxworld

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace PA3

variable {I O : Type} [Fintype I] [Fintype O]

/-- Deterministic states. -/
noncomputable def detSt (g : I → O) : O × I → ℝ := fun t => if g t.2 = t.1 then 1 else 0

lemma detSt_mem (g : I → O) : detSt g ∈ ElemStates I O := by
  refine ⟨fun t => by unfold detSt; split_ifs <;> norm_num, fun x => ?_⟩
  unfold detSt
  simp

lemma pairing_detSt (e : O × I → ℝ) (g : I → O) : pairing e (detSt g) = ∑ x, e (g x, x) := by
  unfold pairing detSt
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (g x)]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb), mul_zero]
  · simp

/-- The local effect `e_{a|x}`. -/
noncomputable def locE (a : O) (x : I) : O × I → ℝ := fun t => if t = (a, x) then 1 else 0

lemma pairing_locE (a : O) (x : I) (ω : O × I → ℝ) : pairing (locE a x) ω = ω (a, x) := by
  unfold pairing locE
  rw [Finset.sum_eq_single (a, x)]
  · simp
  · intro b _ hb
    rw [if_neg hb, zero_mul]
  · simp

lemma locE_indec (a : O) (x : I) : IsIndecomposable (ElemStates I O) (locE a x) := by
  intro e' e'' he' he'' hsum
  by_cases hO : ∃ o0 : O, o0 ≠ a
  · obtain ⟨o0, ho0⟩ := hO
    -- functions with g x ≠ a give zero
    have hzero : ∀ g : I → O, g x ≠ a → pairing e' (detSt g) = 0 := by
      intro g hg
      have h1 := hsum (detSt g) (detSt_mem g)
      rw [pairing_locE] at h1
      have h2 : detSt g (a, x) = 0 := by unfold detSt; simp [hg]
      rw [h2] at h1
      have h3 := he' (detSt g) (detSt_mem g)
      have h4 := he'' (detSt g) (detSt_mem g)
      linarith
    -- e'(o, x') = e'(o0, x') unless (o, x') = (a, x)
    have hconst : ∀ o x', (o, x') ≠ (a, x) → e' (o, x') = e' (o0, x') := by
      intro o x' hne
      by_cases hx : x' = x
      · subst hx
        have hoa : o ≠ a := fun h => hne (by rw [h])
        have h1 := hzero (Function.update (fun _ => o0) x' o) (by simp [hoa])
        have h2 := hzero (fun _ => o0) ho0
        rw [pairing_detSt] at h1 h2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x')] at h1 h2
        have e3 : ∑ y ∈ Finset.univ.erase x', e' (Function.update (fun _ => o0) x' o y, y) =
            ∑ y ∈ Finset.univ.erase x', e' (o0, y) := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
        rw [e3, Function.update_self] at h1
        linarith
      · have h1 := hzero (Function.update (fun _ => o0) x' o) (by
          rw [Function.update_of_ne (Ne.symm hx)]; exact ho0)
        have h2 := hzero (fun _ => o0) ho0
        rw [pairing_detSt] at h1 h2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x')] at h1 h2
        have e3 : ∑ y ∈ Finset.univ.erase x', e' (Function.update (fun _ => o0) x' o y, y) =
            ∑ y ∈ Finset.univ.erase x', e' (o0, y) := by
          refine Finset.sum_congr rfl (fun y hy => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
        rw [e3, Function.update_self] at h1
        linarith
    have htot : ∑ x', e' (o0, x') = 0 := by
      have := hzero (fun _ => o0) ho0
      rwa [pairing_detSt] at this
    refine ⟨e' (a, x) - e' (o0, x), fun ω hω => ?_⟩
    rw [pairing_locE]
    unfold pairing
    rw [Fintype.sum_prod_type_right]
    have hrow : ∀ x', ∑ o, e' (o, x') * ω (o, x') =
        e' (o0, x') + (if x' = x then (e' (a, x) - e' (o0, x)) * ω (a, x) else 0) := by
      intro x'
      have hn := hω.2 x'
      have : ∀ o, e' (o, x') * ω (o, x') = e' (o0, x') * ω (o, x') +
          (if x' = x ∧ o = a then (e' (a, x) - e' (o0, x)) * ω (a, x) else 0) := by
        intro o
        by_cases h : x' = x ∧ o = a
        · obtain ⟨rfl, rfl⟩ := h
          simp
          ring
        · rw [if_neg h, add_zero, hconst o x' (by
            intro he
            apply h
            simp only [Prod.mk.injEq] at he
            exact ⟨he.2, he.1⟩)]
      rw [Finset.sum_congr rfl (fun o _ => this o), Finset.sum_add_distrib, ← Finset.mul_sum, hn,
        mul_one]
      congr 1
      by_cases hx : x' = x
      · rw [if_pos hx, Finset.sum_eq_single a]
        · simp [hx]
        · intro b _ hb
          rw [if_neg (fun h => hb h.2)]
        · simp
      · rw [if_neg hx]
        apply Finset.sum_eq_zero
        intro o _
        rw [if_neg (fun h => hx h.1)]
    rw [Finset.sum_congr rfl (fun x' _ => hrow x'), Finset.sum_add_distrib, htot, zero_add,
      Finset.sum_ite_eq' Finset.univ x, if_pos (Finset.mem_univ _)]
  · -- `O` has the single element `a`
    push_neg at hO
    refine ⟨pairing e' (detSt (fun _ => a)), fun ω hω => ?_⟩
    have hω1 : ∀ t, ω t = detSt (fun _ => a) t := by
      intro t
      obtain ⟨o, x'⟩ := t
      have := hω.2 x'
      have ho : o = a := hO o
      subst ho
      unfold detSt
      simp only [if_true]
      rw [Finset.sum_eq_single o] at this
      · exact this
      · intro b _ hb; exact absurd (hO b) hb
      · simp
    have hωeq : ω = detSt (fun _ => a) := funext hω1
    rw [hωeq, pairing_locE]
    unfold detSt
    simp

section Part1

variable {I O : Type} [Fintype I] [Fintype O]

lemma negmul_mono (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (w : ℝ) (hw : 0 ≤ w) :
    -(w * Real.logb 2 v) ≤ -(w * Real.logb 2 u) ∨ w = 0 ∨ u = 0 := by
  rcases hu.eq_or_lt with h | h
  · right; right; exact h.symm
  · left
    have : Real.logb 2 u ≤ Real.logb 2 v := Real.logb_le_logb_of_le (by norm_num) h huv
    nlinarith

/-- The local measurement at input `x`, indexed by `Fin (card O)`. -/
noncomputable def locMeas (x : I) : Fin (Fintype.card O) → O × I → ℝ :=
  fun k => locE ((Fintype.equivFin O).symm k) x

lemma locMeas_fine (x : I) : IsFineGrained (ElemStates I O) (locMeas x) := by
  refine ⟨⟨fun k ω hω => ?_, fun ω hω => ?_⟩, fun k _ => locE_indec _ _⟩
  · unfold locMeas
    rw [pairing_locE]
    refine ⟨hω.1 _, ?_⟩
    rw [← hω.2 x]
    exact Finset.single_le_sum (f := fun a => ω (a, x)) (fun a _ => hω.1 _) (Finset.mem_univ _)
  · unfold locMeas
    simp only [pairing_locE]
    rw [← hω.2 x]
    exact Equiv.sum_comp (Fintype.equivFin O).symm (fun a => ω (a, x))

lemma locMeas_ent (x : I) (ω : O × I → ℝ) :
    FuchsVdGraaf.entropy (fun k => pairing (locMeas x k) ω) =
      FuchsVdGraaf.entropy fun a => ω (a, x) := by
  unfold FuchsVdGraaf.entropy locMeas
  simp only [pairing_locE]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin O).symm (fun a => ω (a, x) * Real.logb 2 (ω (a, x)))

end Part1

section Gam

variable {B : Type} [Fintype B]

/-- `Γ(u) = ∑_b u_b log₂ (Σu / u_b)` (unnormalized entropy). -/
noncomputable def Gam (u : B → ℝ) : ℝ := ∑ b, -(u b * Real.logb 2 (u b / ∑ b', u b'))

lemma gibbs (a w : B → ℝ) (ha : ∀ c, 0 ≤ a c) (hw : ∀ c, 0 ≤ w c)
    (hsupp : ∀ c, 0 < a c → 0 < w c) :
    ∑ c, a c * Real.logb 2 (w c / a c) ≤ ((∑ c, w c) - ∑ c, a c) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_le_sum
  intro c _
  rcases (ha c).eq_or_lt with h | h
  · rw [← h]; simp; exact div_nonneg (hw c) hl2.le
  · have hwc := hsupp c h
    rw [Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right hl2]
    have := Real.log_le_sub_one_of_pos (div_pos hwc h)
    have e : a c * (w c / a c - 1) = w c - a c := by field_simp
    nlinarith

lemma Gam_nonneg_zero (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) (h0 : ∑ b, u b = 0) : Gam u = 0 := by
  have : ∀ b, u b = 0 := fun b => (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp h0 b
    (Finset.mem_univ b)
  unfold Gam
  simp [this]

lemma Gam_smul (u : B → ℝ) (l : ℝ) (hl : 0 ≤ l) : Gam (fun b => l * u b) = l * Gam u := by
  rcases hl.eq_or_lt with h | h
  · rw [← h]; unfold Gam; simp
  · unfold Gam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [← Finset.mul_sum, mul_div_mul_left _ _ h.ne']
    ring

lemma Gam_add (u v : B → ℝ) (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) :
    Gam u + Gam v ≤ Gam (fun b => u b + v b) := by
  set S := ∑ b, u b with hS
  set T := ∑ b, v b with hT
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun b _ => hu b)
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun b _ => hv b)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hST : ∑ b, (u b + v b) = S + T := by rw [Finset.sum_add_distrib]
  -- key: ∑ u log(u/S) ≥ ∑ u log((u+v)/(S+T))
  have key : ∀ (u v : B → ℝ), (∀ b, 0 ≤ u b) → (∀ b, 0 ≤ v b) →
      ∑ b, u b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b)) ≤
        ∑ b, u b * Real.logb 2 (u b / ∑ b, u b) := by
    intro u v hu hv
    set S := ∑ b, u b
    set T := ∑ b, v b
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun b _ => hu b)
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun b _ => hv b)
    rcases hS0.eq_or_lt with hS | hS
    · have : ∀ b, u b = 0 := fun b =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp hS.symm b (Finset.mem_univ b)
      simp [this]
    · have hg := gibbs u (fun b => S * (u b + v b) / (S + T)) hu
        (fun b => by have := hu b; have := hv b; positivity)
        (fun b hb => by have := hv b; positivity)
      have hsum : ∑ b, S * (u b + v b) / (S + T) = S := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [show (∑ b, u b) + ∑ b, v b = S + T from rfl]
        field_simp
      rw [hsum, sub_self, zero_div] at hg
      have : ∀ b, u b * Real.logb 2 ((u b + v b) / (S + T)) - u b * Real.logb 2 (u b / S) =
          u b * Real.logb 2 (S * (u b + v b) / (S + T) / u b) := by
        intro b
        rcases (hu b).eq_or_lt with h | h
        · rw [← h]; simp
        · have hv' := hv b
          rw [← mul_sub, ← Real.logb_div (by positivity) (by positivity)]
          congr 2
          field_simp
      have h2 : ∑ b, (u b * Real.logb 2 ((u b + v b) / (S + T)) - u b * Real.logb 2 (u b / S)) ≤ 0 := by
        rw [Finset.sum_congr rfl (fun b _ => this b)]
        exact hg
      rw [Finset.sum_sub_distrib] at h2
      linarith
  have k1 := key u v hu hv
  have k2 := key v u hv hu
  have e3 : ∀ b, (v b + u b) / ((∑ b, v b) + ∑ b, u b) = (u b + v b) / ((∑ b, u b) + ∑ b, v b) := by
    intro b
    rw [add_comm (v b), add_comm (∑ b, v b)]
  simp only [e3] at k2
  unfold Gam
  have hST' : ∑ b, (u b + v b) = (∑ b, u b) + ∑ b, v b := Finset.sum_add_distrib
  rw [hST']
  have : ∑ b, -((u b + v b) * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b))) =
      -(∑ b, u b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b))) -
        ∑ b, v b * Real.logb 2 ((u b + v b) / ((∑ b, u b) + ∑ b, v b)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [this]
  simp only [Finset.sum_neg_distrib]
  linarith

lemma Gam_sum {ι : Type} (s : Finset ι) (u : ι → B → ℝ) (hu : ∀ i b, 0 ≤ u i b) :
    ∑ i ∈ s, Gam (u i) ≤ Gam (fun b => ∑ i ∈ s, u i b) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold Gam; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h := Gam_add (u i) (fun b => ∑ j ∈ s, u j b) (hu i)
      (fun b => Finset.sum_nonneg (fun j _ => hu j b))
    have e : (fun b => ∑ j ∈ insert i s, u j b) = fun b => u i b + ∑ j ∈ s, u j b := by
      funext b; rw [Finset.sum_insert hi]
    rw [e]
    linarith

lemma Gam_eq_ent (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) :
    Gam u = (∑ b, u b) * FuchsVdGraaf.entropy (fun b => u b / ∑ b', u b') := by
  rcases (Finset.sum_nonneg (fun b _ => hu b) : (0 : ℝ) ≤ ∑ b, u b).eq_or_lt with h | h
  · rw [Gam_nonneg_zero u hu h.symm, ← h, zero_mul]
  · unfold Gam FuchsVdGraaf.entropy
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    field_simp

end Gam

section Decomp

variable {I O : Type} [Fintype I] [Fintype O]

lemma decomp [Nonempty I] [Nonempty O] (e : O × I → ℝ)
    (he : ∀ ω ∈ ElemStates I O, 0 ≤ pairing e ω) :
    ∃ d : O × I → ℝ, (∀ t, 0 ≤ d t) ∧
      ∀ v : O × I → ℝ, ∀ s : ℝ, (∀ x, ∑ a, v (a, x) = s) → pairing e v = pairing d v := by
  classical
  -- row minima
  have hmin : ∀ x : I, ∃ a0 : O, ∀ a, e (a0, x) ≤ e (a, x) := by
    intro x
    obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ (fun a => e (a, x)) Finset.univ_nonempty
    exact ⟨a0, fun a => ha0 a (Finset.mem_univ a)⟩
  choose g hg using hmin
  set M := ∑ x, e (g x, x) with hM
  have hM0 : 0 ≤ M := by
    have := he (detSt g) (detSt_mem g)
    rwa [pairing_detSt] at this
  set x0 := Classical.arbitrary I
  refine ⟨fun t => e t - e (g t.2, t.2) + (if t.2 = x0 then M else 0), fun t => ?_, fun v s hv => ?_⟩
  · have := hg t.2 t.1
    show 0 ≤ e t - e (g t.2, t.2) + (if t.2 = x0 then M else 0)
    split_ifs <;> linarith
  · unfold pairing
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    have : ∀ x, ∑ a, (e (a, x) - e (g x, x) + (if x = x0 then M else 0)) * v (a, x) =
        ∑ a, e (a, x) * v (a, x) - e (g x, x) * s + (if x = x0 then M * s else 0) := by
      intro x
      have hs := hv x
      simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hs]
      split_ifs
      · rw [← Finset.mul_sum, hs]
      · simp
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ x0, if_pos (Finset.mem_univ _), ← Finset.sum_mul, ← hM]
    ring

lemma Dconst [Nonempty O] {K : Type} [Fintype K] (d : K → O × I → ℝ)
    (hd : ∀ ω ∈ ElemStates I O, ∑ k, pairing (d k) ω = 1) :
    ∃ c : I → ℝ, (∀ a x, ∑ k, d k (a, x) = c x) ∧ ∑ x, c x = 1 := by
  classical
  set a0 := Classical.arbitrary O
  set D : O × I → ℝ := fun t => ∑ k, d k t with hD
  have hDp : ∀ ω ∈ ElemStates I O, pairing D ω = 1 := by
    intro ω hω
    rw [← hd ω hω]
    unfold pairing
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hD, Finset.sum_mul]
  refine ⟨fun x => D (a0, x), fun a x => ?_, ?_⟩
  · have h1 := hDp _ (detSt_mem (Function.update (fun _ => a0) x a))
    have h2 := hDp _ (detSt_mem (fun _ : I => a0))
    rw [pairing_detSt] at h1 h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1 h2
    have e3 : ∑ y ∈ Finset.univ.erase x, D (Function.update (fun _ => a0) x a y, y) =
        ∑ y ∈ Finset.univ.erase x, D (a0, y) := by
      refine Finset.sum_congr rfl (fun y hy => ?_)
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
    rw [e3, Function.update_self] at h1
    show D (a, x) = D (a0, x)
    linarith
  · have := hDp _ (detSt_mem (fun _ : I => a0))
    rwa [pairing_detSt] at this

end Decomp



section Part3

lemma Gam_alt {B : Type} [Fintype B] (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) :
    Gam u = -(∑ b, u b * Real.logb 2 (u b)) + (∑ b, u b) * Real.logb 2 (∑ b, u b) := by
  rcases (Finset.sum_nonneg (fun b _ => hu b) : (0 : ℝ) ≤ ∑ b, u b).eq_or_lt with h | h
  · have h0 : ∀ b, u b = 0 := fun b =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hu b)).mp h.symm b (Finset.mem_univ b)
    unfold Gam; simp [h0]
  · unfold Gam
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rcases (hu b).eq_or_lt with hb | hb
    · rw [← hb]; simp
    · rw [Real.logb_div hb.ne' h.ne']
      ring

lemma condEnt_prod {C Z : Type} [Fintype C] [Fintype Z] [DecidableEq C] [DecidableEq Z]
    (p : C × Z → ℝ) (hp : ∀ t, 0 ≤ p t) :
    condEnt p (fun t => t.1) (fun t => t.2) = ∑ z, Gam (fun c => p (c, z)) := by
  have hlaw1 : law p (fun t => (t.1, t.2)) = p := by
    funext w
    unfold law
    rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      rw [if_neg (by simpa using hb)]
    · simp
  have hlaw2 : law p (fun t => t.2) = fun z => ∑ c, p (c, z) := by
    funext z
    unfold law
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z]
    · simp
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      rw [if_neg hb]
    · simp
  unfold condEnt ent
  rw [hlaw1, hlaw2]
  unfold FuchsVdGraaf.entropy
  rw [Fintype.sum_prod_type_right]
  rw [show (-∑ z, ∑ c, p (c, z) * Real.logb 2 (p (c, z))) - -∑ z, (∑ c, p (c, z)) * Real.logb 2 (∑ c, p (c, z)) =
      ∑ z, (-(∑ c, p (c, z) * Real.logb 2 (p (c, z))) + (∑ c, p (c, z)) * Real.logb 2 (∑ c, p (c, z))) by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Gam_alt _ (fun c => hp _)]

end Part3

section Part3b

variable {IB OB : Type} [Fintype IB] [Fintype OB]

theorem part3 [Nonempty IB] [Nonempty OB] (C M : Type) [Fintype C] [Fintype M]
    (ω : C → M → OB × IB → ℝ) (hω : IsClassicalElemState ω) :
    HplusCond (ElemStates IB OB) ω = ∑ m, ⨅ y : IB, (∑ c, ∑ b, ω c m (b, y)) *
      condEnt (fun t : C × OB => ω t.1 m (t.2, y) / ∑ c', ∑ b', ω c' m (b', y))
        (fun t => t.1) (fun t => t.2) := by
  classical
  obtain ⟨hω0, hωrow, hωtot⟩ := hω
  set Ξ : M → IB → ℝ := fun m y => ∑ b, Gam (fun c => ω c m (b, y)) with hΞ
  -- target in terms of Ξ
  have htarget : ∀ m y, (∑ c, ∑ b, ω c m (b, y)) *
      condEnt (fun t : C × OB => ω t.1 m (t.2, y) / ∑ c', ∑ b', ω c' m (b', y))
        (fun t => t.1) (fun t => t.2) = Ξ m y := by
    intro m y
    set μ := ∑ c, ∑ b, ω c m (b, y) with hμ
    have hμ0 : 0 ≤ μ := Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun b _ => hω0 _ _ _))
    rw [condEnt_prod _ (fun t => div_nonneg (hω0 _ _ _) hμ0)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rcases hμ0.eq_or_lt with h | h
    · have h0 : ∀ c b, ω c m (b, y) = 0 := by
        intro c b
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg
          (fun b _ => hω0 c m (b, y)))).mp h.symm c (Finset.mem_univ c)
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hω0 c m (b, y))).mp h1 b
          (Finset.mem_univ b)
      rw [← h, zero_mul]
      symm
      apply Gam_nonneg_zero _ (fun c => hω0 _ _ _)
      simp [h0]
    · have := Gam_smul (fun c => ω c m (b, y) / μ) μ hμ0
      rw [← this]
      congr 1
      funext c
      field_simp
  simp only [htarget]
  unfold HplusCond
  set S := {h | ∃ (N : ℕ) (f : M → Fin N → OB × IB → ℝ),
    (∀ m, IsMeasurement (ElemStates IB OB) (f m)) ∧
    h = condEnt (fun t : C × M × Fin N => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
      (fun t => t.1) (fun t => (t.2.1, t.2.2))} with hS
  -- value of a measurement family
  have hvalue : ∀ (N : ℕ) (f : M → Fin N → OB × IB → ℝ),
      (∀ m k c, 0 ≤ pairing (f m k) (ω c m)) →
      condEnt (fun t : C × M × Fin N => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
        (fun t => t.1) (fun t => (t.2.1, t.2.2)) =
      ∑ m, ∑ k, Gam (fun c => pairing (f m k) (ω c m)) := by
    intro N f hf
    have := condEnt_prod (C := C) (Z := M × Fin N) (fun t => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
      (fun t => hf _ _ _)
    rw [Fintype.sum_prod_type] at this
    convert this using 1
  -- the argmin choice
  have hargmin : ∀ m, ∃ y0, ∀ y, Ξ m y0 ≤ Ξ m y := by
    intro m
    obtain ⟨y0, -, hy0⟩ := Finset.exists_min_image Finset.univ (Ξ m) Finset.univ_nonempty
    exact ⟨y0, fun y => hy0 y (Finset.mem_univ y)⟩
  choose ym hym using hargmin
  have hinf : ∀ m, (⨅ y, Ξ m y) = Ξ m (ym m) := by
    intro m
    apply le_antisymm (ciInf_le (Finite.bddBelow_range _) _)
    exact le_ciInf (hym m)
  have hmem : (∑ m, ⨅ y, Ξ m y) ∈ S := by
    refine ⟨_, fun m => locMeas (ym m), fun m => (locMeas_fine (ym m)).1, ?_⟩
    have hp : ∀ m k c, pairing (locMeas (ym m) k) (ω c m) = ω c m ((Fintype.equivFin OB).symm k, ym m) := by
      intro m k c
      unfold locMeas
      rw [pairing_locE]
    rw [hvalue _ (fun m => locMeas (ym m)) (fun m k c => by
      show 0 ≤ pairing (locMeas (ym m) k) (ω c m)
      rw [hp]; exact hω0 _ _ _)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hinf m]
    simp only [hp]
    exact (Equiv.sum_comp (Fintype.equivFin OB).symm (fun b => Gam (fun c => ω c m (b, ym m)))).symm
  have hlow : ∀ h ∈ S, (∑ m, ⨅ y, Ξ m y) ≤ h := by
    rintro h ⟨N, f, hf, rfl⟩
    have hd : ∀ m k, ∃ d : OB × IB → ℝ, (∀ t, 0 ≤ d t) ∧
        ∀ v : OB × IB → ℝ, ∀ s : ℝ, (∀ x, ∑ a, v (a, x) = s) → pairing (f m k) v = pairing d v :=
      fun m k => decomp (f m k) (fun ω' hω' => ((hf m).1 k ω' hω').1)
    choose d hd0 hdv using hd
    have hpd : ∀ m k c, pairing (f m k) (ω c m) = pairing (d m k) (ω c m) := by
      intro m k c
      exact hdv m k (ω c m) (∑ b, ω c m (b, Classical.arbitrary IB))
        (fun y => hωrow c m y _)
    have hpos : ∀ m k c, 0 ≤ pairing (f m k) (ω c m) := by
      intro m k c
      rw [hpd]
      exact Finset.sum_nonneg (fun t _ => mul_nonneg (hd0 m k t) (hω0 c m t))
    rw [hvalue N f hpos]
    apply Finset.sum_le_sum
    intro m _
    obtain ⟨cm, hcm, hcm1⟩ := Dconst (d m) (fun ω' hω' => by
      rw [← (hf m).2 ω' hω']
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact (hdv m k ω' 1 (fun x => hω'.2 x)).symm)
    have hcm0 : ∀ y, 0 ≤ cm y := by
      intro y
      rw [← hcm (Classical.arbitrary OB) y]
      exact Finset.sum_nonneg (fun k _ => hd0 m k _)
    have h1 : ∀ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) ≤
        Gam (fun c => pairing (f m k) (ω c m)) := by
      intro k
      have := Gam_sum Finset.univ (fun t c => d m k t * ω c m t)
        (fun t c => mul_nonneg (hd0 m k t) (hω0 c m t))
      simp only [Gam_smul _ _ (hd0 m k _)] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      funext c
      rw [hpd]
      rfl
    have h2 : ∑ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) = ∑ y, cm y * Ξ m y := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [hΞ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hcm b y]
    have h3 : (⨅ y, Ξ m y) ≤ ∑ y, cm y * Ξ m y := by
      calc (⨅ y, Ξ m y) = ∑ y, cm y * (⨅ y, Ξ m y) := by rw [← Finset.sum_mul, hcm1, one_mul]
        _ ≤ ∑ y, cm y * Ξ m y := by
            apply Finset.sum_le_sum
            intro y _
            exact mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) y) (hcm0 y)
    calc (⨅ y, Ξ m y) ≤ ∑ y, cm y * Ξ m y := h3
      _ = ∑ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) := h2.symm
      _ ≤ ∑ k, Gam (fun c => pairing (f m k) (ω c m)) := Finset.sum_le_sum (fun k _ => h1 k)
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hbdd : BddBelow S := ⟨_, hlow⟩
  apply le_antisymm
  · exact csInf_le hbdd hmem
  · exact le_csInf hne hlow

end Part3b

end PA3

namespace L2

open PA3

section Tool

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma law_marg (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (y : β) :
    law p Y y = ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  by_cases h : Y ω = y
  · rw [if_pos h, Finset.sum_eq_single (X ω)]
    · simp [h]
    · intro b _ hb
      rw [if_neg]
      intro h'
      apply hb
      exact (Prod.mk.inj h').1.symm
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h'
    exact h (Prod.mk.inj h').2

lemma law_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (a : α) : 0 ≤ law p X a := by
  unfold law
  exact Finset.sum_nonneg (fun ω _ => by split_ifs <;> simp [hp])

lemma condEnt_gam (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) :
    condEnt p X Y = ∑ y, Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y)) := by
  unfold condEnt ent FuchsVdGraaf.entropy
  rw [Fintype.sum_prod_type_right]
  have hm : ∀ y, law p Y y = ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) := law_marg p X Y
  simp only [hm]
  rw [show (-∑ y, ∑ x, law p (fun ω => (X ω, Y ω)) (x, y) * Real.logb 2 (law p (fun ω => (X ω, Y ω)) (x, y))) -
      -∑ y, (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) * Real.logb 2 (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) =
      ∑ y, (-(∑ x, law p (fun ω => (X ω, Y ω)) (x, y) * Real.logb 2 (law p (fun ω => (X ω, Y ω)) (x, y))) +
        (∑ x, law p (fun ω => (X ω, Y ω)) (x, y)) * Real.logb 2 (∑ x, law p (fun ω => (X ω, Y ω)) (x, y))) by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Gam_alt _ (fun x => law_nonneg p hp _ _)]

lemma Gam_nonneg {B : Type} [Fintype B] (u : B → ℝ) (hu : ∀ b, 0 ≤ u b) : 0 ≤ Gam u := by
  unfold Gam
  apply Finset.sum_nonneg
  intro b _
  have hS : u b ≤ ∑ b', u b' := Finset.single_le_sum (fun b' _ => hu b') (Finset.mem_univ b)
  rcases (hu b).eq_or_lt with h | h
  · rw [← h]; simp
  · have : Real.logb 2 (u b / ∑ b', u b') ≤ 0 := by
      apply Real.logb_nonpos (by norm_num) (div_nonneg (hu b) (le_trans (hu b) hS))
      rw [div_le_one (lt_of_lt_of_le h hS)]
      exact hS
    nlinarith

lemma condEnt_nonneg (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEnt p X Y := by
  rw [condEnt_gam p hp]
  exact Finset.sum_nonneg (fun y _ => Gam_nonneg _ (fun x => law_nonneg p hp _ _))

lemma law_comp {δ : Type} [Fintype δ] [DecidableEq δ] (p : Ω → ℝ) (W : Ω → δ) (F : δ → α) (a : α) :
    law p (fun ω => F (W ω)) a = ∑ w, if F w = a then law p W w else 0 := by
  unfold law
  rw [show (∑ w, if F w = a then ∑ ω, (if W ω = w then p ω else 0) else 0) =
      ∑ w, ∑ ω, (if F w = a ∧ W ω = w then p ω else 0) by
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h : F w = a
    · rw [if_pos h]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      simp [h]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro ω _
      simp [h]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_eq_single (W ω)]
  · by_cases h : F (W ω) = a
    · simp [h]
    · simp [h]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb h.2.symm
  · simp

lemma condEnt_coarsen (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (g : β → γ) :
    condEnt p X Y ≤ condEnt p X (fun ω => g (Y ω)) := by
  classical
  rw [condEnt_gam p hp, condEnt_gam p hp]
  have hlaw : ∀ x z, law p (fun ω => (X ω, g (Y ω))) (x, z) =
      ∑ y ∈ Finset.univ.filter (fun y => g y = z), law p (fun ω => (X ω, Y ω)) (x, y) := by
    intro x z
    have := law_comp p (fun ω => (X ω, Y ω)) (fun w => (w.1, g w.2)) (x, z)
    simp only at this
    rw [this, Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : g y = z
      · simp [h]
      · simp [h]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro h
      exact hb (Prod.mk.inj h).1
    · simp
  simp only [hlaw]
  calc ∑ y, Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y))
      = ∑ z, ∑ y ∈ Finset.univ.filter (fun y => g y = z), Gam (fun x => law p (fun ω => (X ω, Y ω)) (x, y)) := by
        rw [Finset.sum_fiberwise]
    _ ≤ ∑ z, Gam (fun x => ∑ y ∈ Finset.univ.filter (fun y => g y = z), law p (fun ω => (X ω, Y ω)) (x, y)) := by
        apply Finset.sum_le_sum
        intro z _
        exact Gam_sum _ (fun y x => law p (fun ω => (X ω, Y ω)) (x, y)) (fun y x => law_nonneg p hp _ _)

lemma ent_eq_sum (p : Ω → ℝ) (X : Ω → α) :
    ent p X = -∑ ω, p ω * Real.logb 2 (law p X (X ω)) := by
  unfold ent FuchsVdGraaf.entropy
  congr 1
  conv_lhs => arg 2; ext a; rw [show law p X a = ∑ ω, if X ω = a then p ω else 0 from rfl]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.sum_eq_single (X ω)]
  · rw [if_pos rfl]
    rfl
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_mul]
  · simp

lemma ent_equiv {α' : Type} [Fintype α'] [DecidableEq α'] (p : Ω → ℝ) (X : Ω → α) (X' : Ω → α')
    (h : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') : ent p X = ent p X' := by
  rw [ent_eq_sum, ent_eq_sum]
  congr 1
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  congr 2
  unfold law
  refine Finset.sum_congr rfl (fun ω' _ => ?_)
  by_cases h1 : X ω' = X ω
  · rw [if_pos h1, if_pos ((h ω' ω).mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h ω' ω).mpr h2))]

lemma condEnt_congr {Ω' : Type} [Fintype Ω'] (p : Ω → ℝ) (q : Ω' → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hq : ∀ ω, 0 ≤ q ω) (X : Ω → α) (Y : Ω → β) (X' : Ω' → α) (Y' : Ω' → β)
    (h : law p (fun ω => (X ω, Y ω)) = law q (fun ω => (X' ω, Y' ω))) :
    condEnt p X Y = condEnt q X' Y' := by
  rw [condEnt_gam p hp, condEnt_gam q hq, h]

end Tool

end L2

namespace L2

section Chain

variable {Ω γ : Type} [Fintype Ω] [Fintype γ] [DecidableEq γ]

def pre {m k : ℕ} (j : ℕ) (r : Fin m → Fin k) : Fin m → Option (Fin k) :=
  fun l => if l.val < j then some (r l) else none

lemma prefixOf_eq {m k : ℕ} (r : Fin m → Fin k) (s : Fin m) : prefixOf r s = pre s.val r := by
  funext l
  simp only [prefixOf, pre, Fin.lt_iff_val_lt_val]

lemma pre_step {m k : ℕ} (r r' : Fin m → Fin k) (i : Fin m) :
    (r i = r' i ∧ pre i.val r = pre i.val r') ↔ pre (i.val + 1) r = pre (i.val + 1) r' := by
  constructor
  · rintro ⟨h1, h2⟩
    funext l
    simp only [pre]
    by_cases hl : l.val < i.val
    · have := congrFun h2 l
      simp only [pre, if_pos hl] at this
      rw [if_pos (by omega), if_pos (by omega)]
      exact this
    · by_cases hli : l.val = i.val
      · have : l = i := Fin.ext hli
        subst this
        rw [if_pos (by omega), if_pos (by omega), h1]
      · rw [if_neg (by omega), if_neg (by omega)]
  · intro h
    constructor
    · have := congrFun h i
      simp only [pre, if_pos (Nat.lt_succ_self _)] at this
      exact Option.some_injective _ this
    · funext l
      have := congrFun h l
      simp only [pre] at this ⊢
      by_cases hl : l.val < i.val
      · rw [if_pos hl, if_pos hl]
        rw [if_pos (by omega), if_pos (by omega)] at this
        exact this
      · rw [if_neg hl, if_neg hl]

theorem chain (p : Ω → ℝ) {m k : ℕ} (R : Ω → (Fin m → Fin k)) (Z : Ω → γ) :
    condEnt p R Z = ∑ i : Fin m, condEnt p (fun ω => R ω i) (fun ω => (prefixOf (R ω) i, Z ω)) := by
  set E : ℕ → ℝ := fun j => ent p (fun ω => (pre j (R ω), Z ω)) with hE
  have hA : ∀ i : Fin m, ent p (fun ω => (R ω i, (prefixOf (R ω) i, Z ω))) = E (i.val + 1) := by
    intro i
    apply ent_equiv
    intro ω ω'
    simp only [prefixOf_eq, Prod.mk.injEq]
    rw [← pre_step]
    tauto
  have hB : ∀ i : Fin m, ent p (fun ω => (prefixOf (R ω) i, Z ω)) = E i.val := by
    intro i
    simp only [prefixOf_eq, hE]
  have hterm : ∀ i : Fin m, condEnt p (fun ω => R ω i) (fun ω => (prefixOf (R ω) i, Z ω)) =
      E (i.val + 1) - E i.val := by
    intro i
    unfold condEnt
    rw [hA i, hB i]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [Fin.sum_univ_eq_sum_range (fun j => E (j + 1) - E j) m, Finset.sum_range_sub]
  have hEm : E m = ent p (fun ω => (R ω, Z ω)) := by
    apply ent_equiv
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun l => ?_, h2⟩
      have := congrFun h1 l
      simp only [pre, if_pos l.isLt] at this
      exact Option.some_injective _ this
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1], h2⟩
  have hE0 : E 0 = ent p Z := by
    apply ent_equiv
    intro ω ω'
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨-, h2⟩; exact h2
    · intro h2
      refine ⟨funext fun l => ?_, h2⟩
      simp [pre]
  rw [hEm, hE0]
  rfl

end Chain

end L2

namespace L2

open PA3

section P3X

variable {IB OB : Type} [Fintype IB] [Fintype OB]

theorem part3X [Nonempty IB] [Nonempty OB] (C M : Type) [Fintype C] [Fintype M]
    (ω : C → M → OB × IB → ℝ) (hω0 : ∀ c m t, 0 ≤ ω c m t)
    (hωrow : ∀ c m y y', ∑ b, ω c m (b, y) = ∑ b, ω c m (b, y')) :
    HplusCond (ElemStates IB OB) ω = ∑ m, ⨅ y : IB, ∑ b, Gam (fun c => ω c m (b, y)) := by
  classical
  set Ξ : M → IB → ℝ := fun m y => ∑ b, Gam (fun c => ω c m (b, y)) with hΞ
  unfold HplusCond
  set S := {h | ∃ (N : ℕ) (f : M → Fin N → OB × IB → ℝ),
    (∀ m, IsMeasurement (ElemStates IB OB) (f m)) ∧
    h = condEnt (fun t : C × M × Fin N => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
      (fun t => t.1) (fun t => (t.2.1, t.2.2))} with hS
  -- value of a measurement family
  have hvalue : ∀ (N : ℕ) (f : M → Fin N → OB × IB → ℝ),
      (∀ m k c, 0 ≤ pairing (f m k) (ω c m)) →
      condEnt (fun t : C × M × Fin N => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
        (fun t => t.1) (fun t => (t.2.1, t.2.2)) =
      ∑ m, ∑ k, Gam (fun c => pairing (f m k) (ω c m)) := by
    intro N f hf
    have := condEnt_prod (C := C) (Z := M × Fin N) (fun t => pairing (f t.2.1 t.2.2) (ω t.1 t.2.1))
      (fun t => hf _ _ _)
    rw [Fintype.sum_prod_type] at this
    convert this using 1
  -- the argmin choice
  have hargmin : ∀ m, ∃ y0, ∀ y, Ξ m y0 ≤ Ξ m y := by
    intro m
    obtain ⟨y0, -, hy0⟩ := Finset.exists_min_image Finset.univ (Ξ m) Finset.univ_nonempty
    exact ⟨y0, fun y => hy0 y (Finset.mem_univ y)⟩
  choose ym hym using hargmin
  have hinf : ∀ m, (⨅ y, Ξ m y) = Ξ m (ym m) := by
    intro m
    apply le_antisymm (ciInf_le (Finite.bddBelow_range _) _)
    exact le_ciInf (hym m)
  have hmem : (∑ m, ⨅ y, Ξ m y) ∈ S := by
    refine ⟨_, fun m => locMeas (ym m), fun m => (locMeas_fine (ym m)).1, ?_⟩
    have hp : ∀ m k c, pairing (locMeas (ym m) k) (ω c m) = ω c m ((Fintype.equivFin OB).symm k, ym m) := by
      intro m k c
      unfold locMeas
      rw [pairing_locE]
    rw [hvalue _ (fun m => locMeas (ym m)) (fun m k c => by
      show 0 ≤ pairing (locMeas (ym m) k) (ω c m)
      rw [hp]; exact hω0 _ _ _)]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [hinf m]
    simp only [hp]
    exact (Equiv.sum_comp (Fintype.equivFin OB).symm (fun b => Gam (fun c => ω c m (b, ym m)))).symm
  have hlow : ∀ h ∈ S, (∑ m, ⨅ y, Ξ m y) ≤ h := by
    rintro h ⟨N, f, hf, rfl⟩
    have hd : ∀ m k, ∃ d : OB × IB → ℝ, (∀ t, 0 ≤ d t) ∧
        ∀ v : OB × IB → ℝ, ∀ s : ℝ, (∀ x, ∑ a, v (a, x) = s) → pairing (f m k) v = pairing d v :=
      fun m k => decomp (f m k) (fun ω' hω' => ((hf m).1 k ω' hω').1)
    choose d hd0 hdv using hd
    have hpd : ∀ m k c, pairing (f m k) (ω c m) = pairing (d m k) (ω c m) := by
      intro m k c
      exact hdv m k (ω c m) (∑ b, ω c m (b, Classical.arbitrary IB))
        (fun y => hωrow c m y _)
    have hpos : ∀ m k c, 0 ≤ pairing (f m k) (ω c m) := by
      intro m k c
      rw [hpd]
      exact Finset.sum_nonneg (fun t _ => mul_nonneg (hd0 m k t) (hω0 c m t))
    rw [hvalue N f hpos]
    apply Finset.sum_le_sum
    intro m _
    obtain ⟨cm, hcm, hcm1⟩ := Dconst (d m) (fun ω' hω' => by
      rw [← (hf m).2 ω' hω']
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact (hdv m k ω' 1 (fun x => hω'.2 x)).symm)
    have hcm0 : ∀ y, 0 ≤ cm y := by
      intro y
      rw [← hcm (Classical.arbitrary OB) y]
      exact Finset.sum_nonneg (fun k _ => hd0 m k _)
    have h1 : ∀ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) ≤
        Gam (fun c => pairing (f m k) (ω c m)) := by
      intro k
      have := Gam_sum Finset.univ (fun t c => d m k t * ω c m t)
        (fun t c => mul_nonneg (hd0 m k t) (hω0 c m t))
      simp only [Gam_smul _ _ (hd0 m k _)] at this
      refine this.trans (le_of_eq ?_)
      congr 1
      funext c
      rw [hpd]
      rfl
    have h2 : ∑ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) = ∑ y, cm y * Ξ m y := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [hΞ, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hcm b y]
    have h3 : (⨅ y, Ξ m y) ≤ ∑ y, cm y * Ξ m y := by
      calc (⨅ y, Ξ m y) = ∑ y, cm y * (⨅ y, Ξ m y) := by rw [← Finset.sum_mul, hcm1, one_mul]
        _ ≤ ∑ y, cm y * Ξ m y := by
            apply Finset.sum_le_sum
            intro y _
            exact mul_le_mul_of_nonneg_left (ciInf_le (Finite.bddBelow_range _) y) (hcm0 y)
    calc (⨅ y, Ξ m y) ≤ ∑ y, cm y * Ξ m y := h3
      _ = ∑ k, ∑ t : OB × IB, d m k t * Gam (fun c => ω c m t) := h2.symm
      _ ≤ ∑ k, Gam (fun c => pairing (f m k) (ω c m)) := Finset.sum_le_sum (fun k _ => h1 k)
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hbdd : BddBelow S := ⟨_, hlow⟩
  apply le_antisymm
  · exact csInf_le hbdd hmem
  · exact le_csInf hne hlow


end P3X

end L2

namespace L2

open PA3

section Ghost

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

lemma marg_i {n : ℕ} (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap) (i : Fin (n + 1)) (b : OB) (a : OA)
    (yv : Fin (n + 1) → IB) (x : IA) :
    ∑ bv : Fin (n + 1) → OB, (if bv i = b then QB bv a yv x else 0) = P a b x (yv i) := by
  classical
  obtain ⟨-, hsym, hext⟩ := hQB
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i with hσ
  have hσσ : ∀ j, σ (σ j) = j := fun j => Equiv.swap_apply_self _ _ _
  -- reindex `bv = cv ∘ σ`
  have hre : ∑ bv : Fin (n + 1) → OB, (if bv i = b then QB bv a yv x else 0) =
      ∑ cv : Fin (n + 1) → OB, (if (cv ∘ σ) i = b then QB (cv ∘ σ) a yv x else 0) := by
    refine (Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl OB)) _ _ (fun bv => ?_))
    have e : (Equiv.arrowCongr σ (Equiv.refl OB) bv) ∘ σ = bv := by
      funext j
      simp [Equiv.arrowCongr_apply, hσσ]
    rw [e]
  rw [hre]
  have h2 : ∀ cv : Fin (n + 1) → OB, QB (cv ∘ σ) a yv x = QB cv a (yv ∘ σ) x := by
    intro cv
    have := hsym σ cv a (yv ∘ σ) x
    have e : (yv ∘ σ) ∘ σ = yv := by funext j; simp [hσσ]
    rw [e] at this
    exact this
  have h3 : ∀ cv : Fin (n + 1) → OB, (cv ∘ σ) i = cv 0 := by
    intro cv
    simp [hσ, Equiv.swap_apply_right]
  simp only [h2, h3]
  have := hext b a (yv ∘ σ) x
  rw [this]
  simp [Behavior.swap, hσ, Equiv.swap_apply_left]

lemma P_nonneg {n : ℕ} (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap) (a b x y) : 0 ≤ P a b x y := by
  rw [← marg_i P QB hQB 0 b a (fun _ => y) x]
  exact Finset.sum_nonneg (fun bv _ => by split_ifs <;> simp [hQB.1.1])

lemma P_rows [Nonempty OB] {n : ℕ} (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap) (a x y y') : ∑ b, P a b x y = ∑ b, P a b x y' := by
  have h : ∀ y, ∑ b, P a b x y = ∑ bv : Fin (n + 1) → OB, QB bv a (fun _ => y) x := by
    intro y
    simp only [← marg_i P QB hQB 0 _ a (fun _ => y) x]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun bv _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  rw [h y, h y']
  have := hQB.1.2.2.1 ∅ (fun _ => y) (fun _ => y') (by simp) (fun _ => Classical.arbitrary OB) a x
  simpa using this

end Ghost

end L2

namespace L2

open PA3

section Ghost2

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

lemma sum_inst {α : Type} (i1 i2 : Fintype α) (f : α → ℝ) :
    (@Finset.univ α i1).sum f = (@Finset.univ α i2).sum f := by
  have : i1 = i2 := Subsingleton.elim _ _
  subst this
  rfl

noncomputable def eB (n : ℕ) : Fin (Fintype.card (Fin (n + 1) → OB)) ≃ (Fin (n + 1) → OB) :=
  (Fintype.equivFin _).symm

noncomputable def gmeas {n d' : ℕ} (Y : Fin d' → Fin (n + 1) → IB) (m' : Fin d')
    (kk : Fin (Fintype.card (Fin (n + 1) → OB))) :
    (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ :=
  fun t => if t = (eB n kk, Y m') then 1 else 0

lemma pairing_gmeas {n d' : ℕ} (Y : Fin d' → Fin (n + 1) → IB) (m' : Fin d')
    (kk : Fin (Fintype.card (Fin (n + 1) → OB))) (ω : (Fin (n + 1) → OB) × (Fin (n + 1) → IB) → ℝ) :
    pairing (gmeas Y m' kk) ω = ω (eB n kk, Y m') := by
  unfold pairing gmeas
  rw [Finset.sum_eq_single (eB n kk, Y m')]
  · simp
  · intro b _ hb; rw [if_neg hb, zero_mul]
  · simp

lemma gmeas_valid {n d' : ℕ} (Y : Fin d' → Fin (n + 1) → IB) (m' : Fin d') :
    IsMeasurement (MultiStates (Fin (n + 1)) IB OB) (gmeas Y m') := by
  refine ⟨fun kk ω hω => ?_, fun ω hω => ?_⟩
  · rw [pairing_gmeas]
    refine ⟨hω.1 _, ?_⟩
    rw [← hω.2.1 (Y m')]
    convert Finset.single_le_sum (f := fun a => ω (a, Y m')) (fun a _ => hω.1 _) (Finset.mem_univ (eB n kk)) using 1
    all_goals first | rfl | exact sum_inst _ _ _
  · simp only [pairing_gmeas]
    rw [← hω.2.1 (Y m')]
    convert Equiv.sum_comp (eB n) (fun a => ω (a, Y m')) using 1
    exact sum_inst _ _ _

variable [Nonempty IA] [Nonempty IB]

noncomputable def pY {n k d' : ℕ} (pR : (Fin (n + 1) → Fin k) → ℝ)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (Y : Fin d' → Fin (n + 1) → IB) :
    (Fin (n + 1) → Fin k) × Fin d' × Fin (Fintype.card (Fin (n + 1) → OB)) → ℝ :=
  fun t => pairing (gmeas Y t.2.1 t.2.2) (ghostState pR π QB t.1 t.2.1)

lemma pY_nonneg {n k d' : ℕ} (P : Behavior IA IB OA OB) (pR : (Fin (n + 1) → Fin k) → ℝ)
    (hpR : IsProbVec pR) (π : SingleProtocol (n + 1) k d' IA IB OA OB) (hπ : π.IsValid)
    (QB : ExtBehavior n IB IA OB OA) (hQB : IsSymNSExtension QB P.swap)
    (Y : Fin d' → Fin (n + 1) → IB) (t) : 0 ≤ pY pR π QB Y t := by
  unfold pY
  rw [pairing_gmeas]
  unfold ghostState
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (mul_nonneg (hpR.1 _) (hπ.1 _ _ _)) (hQB.1.1 _ _ _ _))

lemma sInf_le_of_mem' (S : Set ℝ) (v B : ℝ) (hv : v ∈ S) (hvB : v ≤ B) (hB : 0 ≤ B) :
    sInf S ≤ B := by
  by_cases hb : BddBelow S
  · exact (csInf_le hb hv).trans hvB
  · rw [Real.sInf_of_not_bddBelow hb]
    exact hB

lemma ghost_le {n k d' : ℕ} (pR : (Fin (n + 1) → Fin k) → ℝ)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (Y : Fin d' → Fin (n + 1) → IB) (B : ℝ) (hB0 : 0 ≤ B)
    (hval : condEnt (pY pR π QB Y) (fun t => t.1) (fun t => (t.2.1, t.2.2)) ≤ B) :
    HplusGhost pR π QB ≤ B := by
  unfold HplusGhost HplusCond
  refine sInf_le_of_mem' _ _ B ⟨_, gmeas Y, fun m => gmeas_valid Y m, ?_⟩ hval hB0
  unfold pY
  congr 1

lemma law_RMB {n k d' : ℕ} (P : Behavior IA IB OA OB) (pR : (Fin (n + 1) → Fin k) → ℝ)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap) (Y : Fin d' → Fin (n + 1) → IB) (i : Fin (n + 1))
    (r : Fin (n + 1) → Fin k) (m' : Fin d') (b : OB) :
    law (pY pR π QB Y) (fun t => (t.1, t.2.1, (eB n t.2.2) i)) (r, m', b) =
      ∑ a, pR r * π.chan r a m' * P a b (π.fX r) (Y m' i) := by
  classical
  unfold law pY
  simp only [pairing_gmeas]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single m']
    · have : ∀ kk : Fin (Fintype.card (Fin (n + 1) → OB)),
          (if (r, m', (eB n kk) i) = (r, m', b) then ghostState pR π QB r m' (eB n kk, Y m') else 0) =
          (if (eB n kk) i = b then ghostState pR π QB r m' (eB n kk, Y m') else 0) := by
        intro kk
        by_cases h : (eB n kk) i = b
        · simp [h]
        · simp [h]
      simp only [this]
      rw [Equiv.sum_comp (eB n) (fun bv => if bv i = b then ghostState pR π QB r m' (bv, Y m') else 0)]
      unfold ghostState
      simp only [ite_mul, Finset.sum_ite_irrel] at *
      have : ∀ bv : Fin (n + 1) → OB, (if bv i = b then ∑ a, pR r * π.chan r a m' * QB bv a (Y m') (π.fX r) else 0) =
          ∑ a, pR r * π.chan r a m' * (if bv i = b then QB bv a (Y m') (π.fX r) else 0) := by
        intro bv
        split_ifs <;> simp
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← Finset.mul_sum, marg_i P QB hQB i b a (Y m') (π.fX r)]
    · intro m'' _ hm
      apply Finset.sum_eq_zero
      intro kk _
      rw [if_neg]
      intro h
      exact hm (Prod.mk.inj (Prod.mk.inj h).2).1
    · simp
  · intro r' _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h
    exact hr (Prod.mk.inj h).1
  · simp

lemma law_single {n k d' : ℕ} (P : Behavior IA IB OA OB) (pR : (Fin (n + 1) → Fin k) → ℝ)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (i : Fin (n + 1))
    (r : Fin (n + 1) → Fin k) (m' : Fin d') (b : OB) :
    law (singleLaw P pR π i) (fun ω => (ω.1, ω.2.2.2, ω.2.2.1)) (r, m', b) =
      ∑ a, pR r * π.chan r a m' * P a b (π.fX r) (π.fY i m') := by
  classical
  unfold law singleLaw
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single m']
      · simp
      · intro m'' _ hm
        rw [if_neg]
        intro h
        exact hm (Prod.mk.inj (Prod.mk.inj h).2).1
      · simp
    · intro b' _ hb
      apply Finset.sum_eq_zero
      intro m'' _
      rw [if_neg]
      intro h
      exact hb (Prod.mk.inj (Prod.mk.inj h).2).2
    · simp
  · intro r' _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h
    exact hr (Prod.mk.inj h).1
  · simp

end Ghost2

end L2

namespace L2

open PA3

section Main

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]

lemma bob_nonneg {n N k d' : ℕ} (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap) (pR : (Fin N → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol N k d' IA IB OA OB) (hπ : π.IsValid) (i : Fin N) (ri : Fin k) (m' : Fin d')
    (u : OB × IB) : 0 ≤ bobState P pR π i ri m' u := by
  unfold bobState
  apply Finset.sum_nonneg
  intro r _
  split_ifs
  · exact Finset.sum_nonneg (fun a _ => mul_nonneg (mul_nonneg (hpR.1 _) (hπ.1 _ _ _))
      (P_nonneg P QB hQB _ _ _ _))
  · exact le_rfl

lemma bob_rows {n N k d' : ℕ} (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap) (pR : (Fin N → Fin k) → ℝ)
    (π : SingleProtocol N k d' IA IB OA OB) (i : Fin N) (ri : Fin k) (m' : Fin d') (y y' : IB) :
    ∑ b, bobState P pR π i ri m' (b, y) = ∑ b, bobState P pR π i ri m' (b, y') := by
  unfold bobState
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b r =>
    if r i = ri then ∑ a, pR r * π.chan r a m' * P a (b, y').1 (π.fX r) (b, y').2 else 0)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs
  · rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b a =>
      pR r * π.chan r a m' * P a (b, y').1 (π.fX r) (b, y').2)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [← Finset.mul_sum]
    rw [P_rows P QB hQB a (π.fX r) y y']
  · simp

theorem lemma2 (n k d' : ℕ) (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap)
    (pR : (Fin (n + 1) → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (hπ : π.IsValid) :
    HplusGhost pR π QB ≤ ∑ i, HplusBob P pR π i ∧
    HplusGhost pR π QB ≤ ∑ i : Fin (n + 1),
      condEnt (singleLaw P pR π i) (fun ω => ω.1 i)
        (fun ω => (prefixOf ω.1 i, ω.2.2.2, π.fG i ω.2.2.2 ω.2.2.1)) := by
  classical
  have hsl : ∀ i (ω : SingleΩ (n + 1) k d' OA OB), 0 ≤ singleLaw P pR π i ω := by
    intro i ω
    unfold singleLaw
    exact mul_nonneg (mul_nonneg (hpR.1 _) (hπ.1 _ _ _)) (P_nonneg P QB hQB _ _ _ _)
  constructor
  · -- inequality (32)
    set Ξ : Fin (n + 1) → Fin d' → IB → ℝ := fun i m' y =>
      ∑ b, Gam (fun ri => bobState P pR π i ri m' (b, y)) with hΞ
    have hargmin : ∀ i m', ∃ y0, ∀ y, Ξ i m' y0 ≤ Ξ i m' y := by
      intro i m'
      obtain ⟨y0, -, hy0⟩ := Finset.exists_min_image Finset.univ (Ξ i m') Finset.univ_nonempty
      exact ⟨y0, fun y => hy0 y (Finset.mem_univ y)⟩
    choose ym hym using hargmin
    have hbob : ∀ i, HplusBob P pR π i = ∑ m', Ξ i m' (ym i m') := by
      intro i
      unfold HplusBob
      rw [part3X (Fin k) (Fin d') (bobState P pR π i) (fun ri m' u => bob_nonneg P QB hQB pR hpR π hπ i ri m' u)
        (fun ri m' y y' => bob_rows P QB hQB pR π i ri m' y y')]
      refine Finset.sum_congr rfl (fun m' _ => ?_)
      apply le_antisymm (ciInf_le (Finite.bddBelow_range _) _)
      exact le_ciInf (hym i m')
    have hRHS0 : 0 ≤ ∑ i, HplusBob P pR π i := by
      apply Finset.sum_nonneg
      intro i _
      rw [hbob i]
      exact Finset.sum_nonneg (fun m' _ => Finset.sum_nonneg (fun b _ =>
        Gam_nonneg _ (fun ri => bob_nonneg P QB hQB pR hpR π hπ i ri m' _)))
    set Y1 : Fin d' → Fin (n + 1) → IB := fun m' i => ym i m' with hY1
    apply ghost_le pR π QB Y1 _ hRHS0
    have hp := pY_nonneg P pR hpR π hπ QB hQB Y1
    rw [chain]
    apply Finset.sum_le_sum
    intro i _
    refine le_trans (condEnt_coarsen _ hp _ _ (fun w => (w.2.1, (eB n w.2.2) i))) ?_
    rw [condEnt_gam _ hp, hbob i, Fintype.sum_prod_type]
    refine le_of_eq (Finset.sum_congr rfl (fun m' _ => ?_))
    rw [hΞ]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    congr 1
    funext ri
    have := law_comp (pY pR π QB Y1) (fun t => (t.1, t.2.1, (eB n t.2.2) i))
      (fun w => (w.1 i, (w.2.1, w.2.2))) (ri, (m', b))
    simp only at this
    rw [this]
    unfold bobState
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Fintype.sum_prod_type]
    by_cases hr : r i = ri
    · rw [if_pos hr, Finset.sum_eq_single m']
      · rw [Finset.sum_eq_single b]
        · rw [if_pos (by show (r i, m', b) = (ri, m', b); rw [hr]), law_RMB P pR π QB hQB Y1 i r m' b]
        · intro b' _ hb'
          rw [if_neg]
          intro h
          exact hb' (Prod.mk.inj (Prod.mk.inj h).2).2
        · simp
      · intro m'' _ hm
        apply Finset.sum_eq_zero
        intro b' _
        rw [if_neg]
        intro h
        exact hm (Prod.mk.inj (Prod.mk.inj h).2).1
      · simp
    · rw [if_neg hr]
      apply Finset.sum_eq_zero
      intro m'' _
      apply Finset.sum_eq_zero
      intro b' _
      rw [if_neg]
      intro h
      exact hr (Prod.mk.inj h).1
  · -- inequality (33)
    set Y2 : Fin d' → Fin (n + 1) → IB := fun m' i => π.fY i m' with hY2
    have hRHS0 : 0 ≤ ∑ i : Fin (n + 1), condEnt (singleLaw P pR π i) (fun ω => ω.1 i)
        (fun ω => (prefixOf ω.1 i, ω.2.2.2, π.fG i ω.2.2.2 ω.2.2.1)) :=
      Finset.sum_nonneg (fun i _ => condEnt_nonneg _ (hsl i) _ _)
    apply ghost_le pR π QB Y2 _ hRHS0
    have hp := pY_nonneg P pR hpR π hπ QB hQB Y2
    rw [chain]
    apply Finset.sum_le_sum
    intro i _
    refine le_trans (condEnt_coarsen _ hp _ _
      (fun w => (w.1, w.2.1, π.fG i w.2.1 ((eB n w.2.2) i)))) ?_
    refine le_of_eq (condEnt_congr _ _ hp (hsl i) _ _ _ _ ?_)
    have hW : law (pY pR π QB Y2) (fun t => (t.1, t.2.1, (eB n t.2.2) i)) =
        law (singleLaw P pR π i) (fun ω => (ω.1, ω.2.2.2, ω.2.2.1)) := by
      funext w
      obtain ⟨r, m', b⟩ := w
      rw [law_RMB P pR π QB hQB Y2 i r m' b, law_single P pR π i r m' b]
    funext z
    have h1 := law_comp (pY pR π QB Y2) (fun t => (t.1, t.2.1, (eB n t.2.2) i))
      (fun w => (w.1 i, (prefixOf w.1 i, w.2.1, π.fG i w.2.1 w.2.2))) z
    have h2 := law_comp (singleLaw P pR π i) (fun ω => (ω.1, ω.2.2.2, ω.2.2.1))
      (fun w => (w.1 i, (prefixOf w.1 i, w.2.1, π.fG i w.2.1 w.2.2))) z
    simp only at h1 h2
    rw [h1, h2, hW]

end Main

end L2

theorem solution {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (n k d' : ℕ) (P : Behavior IA IB OA OB) (QB : ExtBehavior n IB IA OB OA)
    (hQB : IsSymNSExtension QB P.swap)
    (pR : (Fin (n + 1) → Fin k) → ℝ) (hpR : IsProbVec pR)
    (π : SingleProtocol (n + 1) k d' IA IB OA OB) (hπ : π.IsValid) :
    HplusGhost pR π QB ≤ ∑ i, HplusBob P pR π i ∧
    HplusGhost pR π QB ≤ ∑ i : Fin (n + 1),
      condEnt (singleLaw P pR π i) (fun ω => ω.1 i)
        (fun ω => (prefixOf ω.1 i, ω.2.2.2, π.fG i ω.2.2.2 ω.2.2.1)) :=
  L2.lemma2 n k d' P QB hQB pR hpR π hπ
