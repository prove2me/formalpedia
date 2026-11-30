-- Prove2me | solution 1 for SSLMultiView.bayes_error_ssl_representations
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-25T22:47:55.492808+00:00
-- url     : https://prove2.me/submissions/ee10c6e1-7061-44bf-a2be-e6a5fb3fc32b

import Mathlib
import Definitions.hex_a9.hex_ee.Def_SSLMultiView_Basic

set_option autoImplicit false

open Real

namespace S72E
open SSLMultiView

lemma law_comp_inj {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (f : Ω → α) (φ : α → β) (hφ : Function.Injective φ) (a : α) :
    law P (fun ω => φ (f ω)) (φ a) = law P f a := by
  unfold law
  congr 1
  ext ω
  simp [hφ.eq_iff]

lemma law_comp_notin {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (P : Ω → ℝ) (f : Ω → α) (φ : α → β) (b : β) (hb : ∀ a, φ a ≠ b) :
    law P (fun ω => φ (f ω)) b = 0 := by
  unfold law
  rw [Finset.sum_eq_zero]
  intro ω hω
  simp only [Finset.mem_filter] at hω
  exact absurd hω.2 (hb _)

lemma entropy_comp_inj {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (P : Ω → ℝ) (f : Ω → α) (φ : α → β) (hφ : Function.Injective φ) :
    entropy P (fun ω => φ (f ω)) = entropy P f := by
  unfold entropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
  · rw [Finset.sum_image (fun x _ y _ h => hφ h)]
    exact Finset.sum_congr rfl (fun a _ => by rw [law_comp_inj P f φ hφ a])
  · intro b _ hb
    have : ∀ a, φ a ≠ b := fun a ha => hb (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
    rw [law_comp_notin P f φ b this]; simp

end S72E
namespace S72N
open SSLMultiView

lemma sum_law {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : Ω → ℝ) (f : Ω → α) (φ : α → ℝ) :
    ∑ a, law P f a * φ a = ∑ ω, P ω * φ (f ω) := by
  unfold law
  simp_rw [Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ f (fun ω => P ω * φ (f ω))]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun ω hω => ?_))
  simp only [Finset.mem_filter] at hω
  rw [hω.2]

lemma entropy_eq {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : Ω → ℝ) (f : Ω → α) :
    entropy P f = -∑ ω, P ω * Real.log (law P f (f ω)) := by
  unfold entropy
  have := sum_law P f (fun a => Real.log (law P f a))
  rw [← this, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Real.negMulLog]; ring

lemma marg {Ω α γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [DecidableEq γ]
    (P : Ω → ℝ) (f : Ω → α) (h : Ω → γ) (c : γ) :
    ∑ a, law P (fun ω => (f ω, h ω)) (a, c) = law P h c := by
  unfold law
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => h ω = c)) f P]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.filter_filter]
  congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  tauto

lemma law_ge {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (f : Ω → α) (ω : Ω) : P ω ≤ law P f (f ω) := by
  unfold law
  exact Finset.single_le_sum (f := P) (fun ω _ => hP ω) (by simp)

lemma law_nn {Ω α : Type*} [Fintype Ω] [DecidableEq α] (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω)
    (f : Ω → α) (a : α) : 0 ≤ law P f a := by
  unfold law; exact Finset.sum_nonneg (fun ω _ => hP ω)

lemma cmi_nonneg {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] [DecidableEq γ] (P : Ω → ℝ) (hP : IsPMF P)
    (f : Ω → α) (g : Ω → β) (h : Ω → γ) : 0 ≤ condMutualInfo P f g h := by
  obtain ⟨hP0, hP1⟩ := hP
  set Lfh := law P (fun ω => (f ω, h ω))
  set Lgh := law P (fun ω => (g ω, h ω))
  set Lh := law P h
  set L := law P (fun ω => (f ω, g ω, h ω))
  set φ : α × β × γ → ℝ := fun x => Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 / L x
  -- termwise
  have key : ∀ ω, P ω * (Real.log (Lfh (f ω, h ω)) + Real.log (Lgh (g ω, h ω)) -
      Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω))) ≤ P ω * φ (f ω, g ω, h ω) - P ω := by
    intro ω
    rcases (hP0 ω).lt_or_eq with hp | hp
    · have h1 : 0 < Lfh (f ω, h ω) := lt_of_lt_of_le hp (law_ge P hP0 (fun ω => (f ω, h ω)) ω)
      have h2 : 0 < Lgh (g ω, h ω) := lt_of_lt_of_le hp (law_ge P hP0 (fun ω => (g ω, h ω)) ω)
      have h3 : 0 < Lh (h ω) := lt_of_lt_of_le hp (law_ge P hP0 h ω)
      have h4 : 0 < L (f ω, g ω, h ω) := lt_of_lt_of_le hp (law_ge P hP0 (fun ω => (f ω, g ω, h ω)) ω)
      have hr : 0 < φ (f ω, g ω, h ω) := by
        simp only [φ]; positivity
      have e : Real.log (Lfh (f ω, h ω)) + Real.log (Lgh (g ω, h ω)) -
          Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω)) = Real.log (φ (f ω, g ω, h ω)) := by
        simp only [φ]
        have hA : 0 < Lfh (f ω, h ω) * Lgh (g ω, h ω) / Lh (h ω) := by positivity
        rw [Real.log_div hA.ne' h4.ne', Real.log_div (mul_pos h1 h2).ne' h3.ne',
          Real.log_mul h1.ne' h2.ne']
      rw [e]
      have := Real.log_le_sub_one_of_pos hr
      nlinarith
    · rw [← hp]; simp
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => key ω)
  rw [Finset.sum_sub_distrib, hP1] at hsum
  have hφ : ∑ ω, P ω * φ (f ω, g ω, h ω) ≤ 1 := by
    rw [← sum_law P (fun ω => (f ω, g ω, h ω)) φ]
    calc ∑ x, L x * φ x ≤ ∑ x : α × β × γ, Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          have hn : 0 ≤ Lfh (x.1, x.2.2) * Lgh (x.2.1, x.2.2) / Lh x.2.2 := by
            have := law_nn P hP0 (fun ω => (f ω, h ω)) (x.1, x.2.2)
            have := law_nn P hP0 (fun ω => (g ω, h ω)) (x.2.1, x.2.2)
            have := law_nn P hP0 h x.2.2
            positivity
          by_cases hx : L x = 0
          · rw [hx, zero_mul]; exact hn
          · simp only [φ]; rw [mul_div_cancel₀ _ hx]
      _ = ∑ c, Lh c := by
          simp only [Fintype.sum_prod_type]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          have e : ∑ a, ∑ b, Lfh (a, c) * Lgh (b, c) / Lh c =
              (∑ a, Lfh (a, c)) * (∑ b, Lgh (b, c)) / Lh c := by
            rw [Finset.sum_mul_sum, Finset.sum_div]; simp_rw [Finset.sum_div]
          rw [e, marg P f h c, marg P g h c]
          exact mul_self_div_self _
      _ = 1 := by
          have := sum_law P h (fun _ => 1)
          simp only [mul_one] at this
          rw [this, hP1]
  have hc : condMutualInfo P f g h = -∑ ω, P ω * (Real.log (Lfh (f ω, h ω)) +
      Real.log (Lgh (g ω, h ω)) - Real.log (Lh (h ω)) - Real.log (L (f ω, g ω, h ω))) := by
    unfold condMutualInfo
    rw [entropy_eq P (fun ω => (f ω, h ω)), entropy_eq P (fun ω => (g ω, h ω)),
      entropy_eq P (fun ω => (f ω, g ω, h ω)), entropy_eq P h]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hc]
  linarith

end S72N
namespace S72F
open SSLMultiView S72N

lemma marg2 {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : Ω → ℝ) (f : Ω → α) (g : Ω → β) (a : α) :
    ∑ b, law P (fun ω => (f ω, g ω)) (a, b) = law P f a := by
  unfold law
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun ω => f ω = a)) g P]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.filter_filter]
  congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]

lemma feder {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty β] (P : Ω → ℝ) (hP : IsPMF P) (f : Ω → α) (g : Ω → β) :
    let M : α → ℝ := fun a => ⨆ b, law P (fun ω => (f ω, g ω)) (a, b)
    (∀ a b, law P (fun ω => (f ω, g ω)) (a, b) ≤ M a) ∧ (∀ a, M a ≤ law P f a) ∧
    (∀ a, law P f a ≤ (Fintype.card β : ℝ) * M a) ∧
    (0 < ∑ a, M a → -Real.log (∑ a, M a) ≤
      entropy P (fun ω => (f ω, g ω)) - entropy P f) := by
  intro M
  obtain ⟨hP0, hP1⟩ := hP
  have hle : ∀ a b, law P (fun ω => (f ω, g ω)) (a, b) ≤ M a := fun a b =>
    le_ciSup (f := fun b => law P (fun ω => (f ω, g ω)) (a, b)) (Set.finite_range _).bddAbove b
  have hMle : ∀ a, M a ≤ law P f a := by
    intro a
    refine ciSup_le (fun b => ?_)
    rw [← marg2 P f g a]
    exact Finset.single_le_sum (f := fun b => law P (fun ω => (f ω, g ω)) (a, b))
      (fun b _ => law_nn P hP0 _ _) (Finset.mem_univ b)
  have hge : ∀ a, law P f a ≤ (Fintype.card β : ℝ) * M a := by
    intro a
    rw [← marg2 P f g a]
    calc ∑ b, law P (fun ω => (f ω, g ω)) (a, b) ≤ ∑ _b : β, M a := Finset.sum_le_sum (fun b _ => hle a b)
      _ = _ := by simp
  refine ⟨hle, hMle, hge, fun hS => ?_⟩
  set S := ∑ a, M a
  set Lf := law P f
  set L := law P (fun ω => (f ω, g ω))
  have key : ∀ ω, P ω * (Real.log (L (f ω, g ω)) - Real.log (Lf (f ω)) - Real.log S) ≤
      P ω * (M (f ω) / (Lf (f ω) * S)) - P ω := by
    intro ω
    rcases (hP0 ω).lt_or_eq with hp | hp
    · have h1 : 0 < L (f ω, g ω) := lt_of_lt_of_le hp (law_ge P hP0 (fun ω => (f ω, g ω)) ω)
      have h2 : 0 < Lf (f ω) := lt_of_lt_of_le hp (law_ge P hP0 f ω)
      have h3 : 0 < M (f ω) := lt_of_lt_of_le h1 (hle _ _)
      have hl : Real.log (L (f ω, g ω)) ≤ Real.log (M (f ω)) := Real.log_le_log h1 (hle _ _)
      have e2 : Real.log (M (f ω)) - Real.log (Lf (f ω)) - Real.log S =
          Real.log (M (f ω) / (Lf (f ω) * S)) := by
        rw [Real.log_div h3.ne' (mul_pos h2 hS).ne', Real.log_mul h2.ne' hS.ne']; ring
      have hr : 0 < M (f ω) / (Lf (f ω) * S) := by positivity
      have := Real.log_le_sub_one_of_pos hr
      calc P ω * (Real.log (L (f ω, g ω)) - Real.log (Lf (f ω)) - Real.log S)
          ≤ P ω * Real.log (M (f ω) / (Lf (f ω) * S)) :=
            mul_le_mul_of_nonneg_left (by linarith [e2]) hp.le
        _ ≤ P ω * (M (f ω) / (Lf (f ω) * S) - 1) := mul_le_mul_of_nonneg_left this hp.le
        _ = _ := by ring
    · rw [← hp]; simp
  have hM0 : ∀ a, 0 ≤ M a := fun a =>
    le_trans (law_nn P hP0 _ (a, Classical.arbitrary β)) (hle a _)
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => key ω)
  rw [Finset.sum_sub_distrib, hP1] at hsum
  have hφ : ∑ ω, P ω * (M (f ω) / (Lf (f ω) * S)) ≤ 1 := by
    rw [← sum_law P f (fun a => M a / (Lf a * S))]
    calc ∑ a, Lf a * (M a / (Lf a * S)) ≤ ∑ a, M a / S := Finset.sum_le_sum (fun a _ => by
          by_cases h : Lf a = 0
          · rw [h, zero_mul]; exact div_nonneg (hM0 a) hS.le
          · apply le_of_eq; field_simp)
      _ = 1 := by rw [← Finset.sum_div]; exact div_self hS.ne'
  have hc : entropy P (fun ω => (f ω, g ω)) - entropy P f =
      -∑ ω, P ω * (Real.log (L (f ω, g ω)) - Real.log (Lf (f ω)) - Real.log S) - Real.log S := by
    rw [entropy_eq P (fun ω => (f ω, g ω)), entropy_eq P f]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, hP1]; ring
  rw [hc]
  linarith

end S72F
namespace S72G
open SSLMultiView S72N S72F

lemma fano {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Nonempty β] (P : Ω → ℝ) (hP : IsPMF P) (f : Ω → α) (g : Ω → β) :
    entropy P (fun ω => (f ω, g ω)) - entropy P f ≤
      Real.log 2 + (1 - ∑ a, ⨆ b, law P (fun ω => (f ω, g ω)) (a, b)) *
        Real.log (Fintype.card β : ℝ) := by
  obtain ⟨hP0, hP1⟩ := hP
  set L := law P (fun ω => (f ω, g ω))
  set Lf := law P f
  set m : ℝ := (Fintype.card β : ℝ)
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hstar : ∀ a, ∃ b, ∀ b', L (a, b') ≤ L (a, b) := fun a =>
    Finite.exists_max (fun b => L (a, b))
  choose ts hts using hstar
  have hM : ∀ a, (⨆ b, L (a, b)) = L (a, ts a) := fun a =>
    le_antisymm (ciSup_le (hts a)) (le_ciSup (f := fun b => L (a, b)) (Set.finite_range _).bddAbove _)
  simp_rw [hM]
  set q : α × β → ℝ := fun x => (if x.2 = ts x.1 then 1 / 2 else 0) + 1 / (2 * m)
  have hq0 : ∀ x, 0 < q x := fun x => by
    simp only [q]; split_ifs <;> positivity
  have hqs : ∀ a, ∑ b, q (a, b) = 1 := by
    intro a
    simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [m]; field_simp; ring
  set ind : α × β → ℝ := fun x => if x.2 = ts x.1 then 0 else 1
  have hlq : ∀ x, -Real.log (q x) ≤ Real.log 2 + ind x * Real.log m := by
    intro x
    simp only [q, ind]
    have hpos : 0 < 1 / (2 * m) := by positivity
    split_ifs with h
    · have hle : (1 : ℝ) / 2 ≤ 1 / 2 + 1 / (2 * m) := by linarith
      have := Real.log_le_log (by norm_num) hle
      have e : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      rw [zero_mul, add_zero]; linarith
    · rw [zero_add, one_mul, one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity)]
      linarith
  -- Gibbs
  have key : ∀ ω, P ω * (Real.log (Lf (f ω)) - Real.log (L (f ω, g ω)) + Real.log (q (f ω, g ω))) ≤
      P ω * (Lf (f ω) * q (f ω, g ω) / L (f ω, g ω)) - P ω := by
    intro ω
    rcases (hP0 ω).lt_or_eq with hp | hp
    · have h1 : 0 < L (f ω, g ω) := lt_of_lt_of_le hp (law_ge P hP0 (fun ω => (f ω, g ω)) ω)
      have h2 : 0 < Lf (f ω) := lt_of_lt_of_le hp (law_ge P hP0 f ω)
      have h3 := hq0 (f ω, g ω)
      have e2 : Real.log (Lf (f ω)) - Real.log (L (f ω, g ω)) + Real.log (q (f ω, g ω)) =
          Real.log (Lf (f ω) * q (f ω, g ω) / L (f ω, g ω)) := by
        rw [Real.log_div (by positivity) h1.ne', Real.log_mul h2.ne' h3.ne']; ring
      have := Real.log_le_sub_one_of_pos (show 0 < Lf (f ω) * q (f ω, g ω) / L (f ω, g ω) by positivity)
      rw [e2]
      calc P ω * Real.log (Lf (f ω) * q (f ω, g ω) / L (f ω, g ω))
          ≤ P ω * (Lf (f ω) * q (f ω, g ω) / L (f ω, g ω) - 1) := mul_le_mul_of_nonneg_left this hp.le
        _ = _ := by ring
    · rw [← hp]; simp
  have hsum := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => key ω)
  rw [Finset.sum_sub_distrib, hP1] at hsum
  have hφ : ∑ ω, P ω * (Lf (f ω) * q (f ω, g ω) / L (f ω, g ω)) ≤ 1 := by
    rw [← sum_law P (fun ω => (f ω, g ω)) (fun x => Lf x.1 * q x / L x)]
    calc ∑ x, L x * (Lf x.1 * q x / L x) ≤ ∑ x : α × β, Lf x.1 * q x :=
          Finset.sum_le_sum (fun x _ => by
            by_cases h : L x = 0
            · rw [h, zero_mul]; exact mul_nonneg (law_nn P hP0 f _) (hq0 x).le
            · apply le_of_eq; field_simp)
      _ = ∑ a, Lf a := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp only; rw [← Finset.mul_sum, hqs a, mul_one]
      _ = 1 := by
          have := sum_law P f (fun _ => 1)
          simp only [mul_one] at this
          rw [this, hP1]
  -- the bound on -sum P log q
  have hb : -∑ ω, P ω * Real.log (q (f ω, g ω)) ≤
      Real.log 2 + (1 - ∑ a, L (a, ts a)) * Real.log m := by
    have h1 : ∑ ω, P ω * ind (f ω, g ω) = 1 - ∑ a, L (a, ts a) := by
      rw [← sum_law P (fun ω => (f ω, g ω)) ind]
      rw [Fintype.sum_prod_type, ← hP1]
      have := sum_law P (fun ω => (f ω, g ω)) (fun _ => 1)
      simp only [mul_one] at this
      rw [← this, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [ind, mul_ite, mul_zero, mul_one]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b = ts a)]
      simp [Finset.filter_eq', L]
    calc -∑ ω, P ω * Real.log (q (f ω, g ω)) = ∑ ω, P ω * (-Real.log (q (f ω, g ω))) := by
          rw [← Finset.sum_neg_distrib]; simp
      _ ≤ ∑ ω, P ω * (Real.log 2 + ind (f ω, g ω) * Real.log m) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hlq _) (hP0 ω))
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, hP1, ← h1]
          simp only [Finset.sum_mul, mul_assoc]; ring
  have hc : entropy P (fun ω => (f ω, g ω)) - entropy P f =
      ∑ ω, P ω * (Real.log (Lf (f ω)) - Real.log (L (f ω, g ω)) + Real.log (q (f ω, g ω))) -
        ∑ ω, P ω * Real.log (q (f ω, g ω)) := by
    rw [entropy_eq P (fun ω => (f ω, g ω)), entropy_eq P f]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hc]
  linarith

end S72G
namespace S72M
open SSLMultiView S72E S72N
theorem mt_bound {X S T Zs : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] [Fintype Zs] [DecidableEq Zs]
    (P : X × S × T → ℝ) (hP : IsPMF P) (F : X → Zs) :
    mutualInfo P (rep F) signalS - condMutualInfo P inputX signalS taskT -
        condMutualInfo P (rep F) inputX signalTask ≤ mutualInfo P (rep F) taskT := by
  have hC := cmi_nonneg P hP (rep F) inputX signalTask
  have hA : 0 ≤ entropy P (fun ω => (rep F ω, signalS ω)) + entropy P (fun ω => (taskT ω, signalS ω))
      - entropy P (fun ω => (rep F ω, taskT ω, signalS ω)) - entropy P signalS :=
    cmi_nonneg P hP (rep F) taskT signalS
  have hB : 0 ≤ entropy P (fun ω => (inputX ω, rep F ω, taskT ω)) +
      entropy P (fun ω => (signalS ω, rep F ω, taskT ω)) -
      entropy P (fun ω => (inputX ω, signalS ω, rep F ω, taskT ω)) -
      entropy P (fun ω => (rep F ω, taskT ω)) :=
    cmi_nonneg P hP inputX signalS (fun ω => (rep F ω, taskT ω))
  have e1 : entropy P (fun ω => (taskT ω, signalS ω)) = entropy P (fun ω => (signalS ω, taskT ω)) :=
    entropy_comp_inj P (fun ω => (signalS ω, taskT ω)) (fun p : S × T => (p.2, p.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
  have e2 : entropy P (fun ω => (signalS ω, rep F ω, taskT ω)) =
      entropy P (fun ω => (rep F ω, taskT ω, signalS ω)) :=
    entropy_comp_inj P (fun ω => (rep F ω, taskT ω, signalS ω)) (fun p : Zs × T × S => (p.2.2, p.1, p.2.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1))
  have e3 : entropy P (fun ω => (inputX ω, rep F ω, taskT ω)) =
      entropy P (fun ω => (inputX ω, taskT ω)) :=
    entropy_comp_inj P (fun ω => (inputX ω, taskT ω)) (fun p : X × T => (p.1, F p.1, p.2))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)
  have e4 : entropy P (fun ω => (inputX ω, signalS ω, rep F ω, taskT ω)) =
      entropy P (fun ω => (inputX ω, signalS ω, taskT ω)) :=
    entropy_comp_inj P (fun ω => (inputX ω, signalS ω, taskT ω))
      (fun p : X × S × T => (p.1, p.2.1, F p.1, p.2.2))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2))
  rw [e1] at hA; rw [e2, e3, e4] at hB
  unfold mutualInfo
  have hD : condMutualInfo P inputX signalS taskT = entropy P (fun ω => (inputX ω, taskT ω)) +
      entropy P (fun ω => (signalS ω, taskT ω)) - entropy P (fun ω => (inputX ω, signalS ω, taskT ω)) -
      entropy P taskT := rfl
  rw [hD]
  linarith
end S72M
namespace S72H
open SSLMultiView S72E S72N S72F S72G S72M

lemma dpi {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (P : Ω → ℝ) (hP : IsPMF P) (f : Ω → α) (G : α → γ) (g : Ω → β) :
    mutualInfo P (fun ω => G (f ω)) g ≤ mutualInfo P f g := by
  have h := cmi_nonneg P hP f g (fun ω => G (f ω))
  unfold condMutualInfo at h
  have e1 : entropy P (fun ω => (f ω, G (f ω))) = entropy P f :=
    entropy_comp_inj P f (fun a => (a, G a)) (fun a b h => by simp only [Prod.mk.injEq] at h; exact h.1)
  have e2 : entropy P (fun ω => (f ω, g ω, G (f ω))) = entropy P (fun ω => (f ω, g ω)) :=
    entropy_comp_inj P (fun ω => (f ω, g ω)) (fun p : α × β => (p.1, p.2, G p.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
  have e3 : entropy P (fun ω => (g ω, G (f ω))) = entropy P (fun ω => (G (f ω), g ω)) :=
    entropy_comp_inj P (fun ω => (G (f ω), g ω)) (fun p : γ × β => (p.2, p.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
  rw [e1, e2, e3] at h
  unfold mutualInfo
  linarith

lemma mi_inj {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (P : Ω → ℝ) (f : Ω → α) (e : α → γ) (he : Function.Injective e)
    (g : Ω → β) : mutualInfo P (fun ω => e (f ω)) g = mutualInfo P f g := by
  unfold mutualInfo
  rw [entropy_comp_inj P f e he, entropy_comp_inj P (fun ω => (f ω, g ω))
    (fun p : α × β => (e p.1, p.2)) (fun p q h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext (he h.1) h.2)]

lemma part {X S T Zs : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] [Fintype Zs] [DecidableEq Zs]
    (P : X × S × T → ℝ) (hP : IsPMF P) [Nonempty T] (hT : 2 ≤ Fintype.card T)
    (ε : ℝ) (hε : MultiViewAssumption P ε) (Fsup F : X → Zs)
    (hsupeq : mutualInfo P (rep Fsup) taskT = mutualInfo P inputX taskT)
    (hF : mutualInfo P inputX signalS ≤ mutualInfo P (rep F) signalS) :
    ∃ Pbar : ℝ, bayesError P (rep F) taskT = thresh (Fintype.card T) Pbar ∧
      -(Real.log (1 - bayesError P (rep Fsup) taskT) + Real.log 2) / Real.log (Fintype.card T : ℝ) ≤
        Pbar ∧
      Pbar ≤ 1 - Real.exp (-(Real.log 2 +
        bayesError P (rep Fsup) taskT * Real.log (Fintype.card T : ℝ) + ε)) := by
  -- facts for F
  obtain ⟨hle, hMle, hge, hfm⟩ := feder P hP (rep F) taskT
  have hfa := fano P hP (rep F) taskT
  obtain ⟨_, _, _, hfm2⟩ := feder P hP (rep Fsup) taskT
  have hfa2 := fano P hP (rep Fsup) taskT
  have hbe : bayesError P (rep F) taskT =
      1 - ∑ a, ⨆ b, law P (fun ω => (rep F ω, taskT ω)) (a, b) := rfl
  have hbe2 : bayesError P (rep Fsup) taskT =
      1 - ∑ a, ⨆ b, law P (fun ω => (rep Fsup ω, taskT ω)) (a, b) := rfl
  set M : Zs → ℝ := fun a => ⨆ b, law P (fun ω => (rep F ω, taskT ω)) (a, b) with hMdef
  set S' := ∑ a, M a with hS'
  set S2 := ∑ a, ⨆ b, law P (fun ω => (rep Fsup ω, taskT ω)) (a, b) with hS2
  have hsumlaw : ∀ G : X → Zs, ∑ a, law P (rep G) a = 1 := by
    intro G
    have := sum_law P (rep G) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hP.2]
  have hS1 : S' ≤ 1 := by
    rw [← hsumlaw F]; exact Finset.sum_le_sum (fun a _ => hMle a)
  have hm2 : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hT
  have hlogm : 0 < Real.log (Fintype.card T : ℝ) := Real.log_pos (by linarith)
  have hSm : 1 ≤ (Fintype.card T : ℝ) * S' := by
    rw [← hsumlaw F, hS', Finset.mul_sum]; exact Finset.sum_le_sum (fun a _ => hge a)
  have hSpos : 0 < S' := by
    by_contra h; push_neg at h; nlinarith
  have hS2pos : 0 < S2 := by
    obtain ⟨_, hMle2, hge2, _⟩ := feder P hP (rep Fsup) taskT
    have : 1 ≤ (Fintype.card T : ℝ) * S2 := by
      rw [← hsumlaw Fsup, hS2, Finset.mul_sum]; exact Finset.sum_le_sum (fun a _ => hge2 a)
    by_contra h; push_neg at h; nlinarith
  have hfm' := hfm hSpos
  have hfm2' := hfm2 hS2pos
  -- information facts
  have hdpi : mutualInfo P (rep F) taskT ≤ mutualInfo P inputX taskT := dpi P hP inputX F taskT
  have hsT : mutualInfo P (rep Fsup) taskT = entropy P (rep Fsup) + entropy P taskT -
      entropy P (fun ω => (rep Fsup ω, taskT ω)) := rfl
  have hFT : mutualInfo P (rep F) taskT = entropy P (rep F) + entropy P taskT -
      entropy P (fun ω => (rep F ω, taskT ω)) := rfl
  -- I(Z;T) ≥ I(X;T) - ε
  have hA := cmi_nonneg P hP (rep F) taskT signalS
  have hB := cmi_nonneg P hP inputX signalS (fun ω => (rep F ω, taskT ω))
  have hC := hε.2
  unfold condMutualInfo at hA hB hC
  have e1 : entropy P (fun ω => (taskT ω, signalS ω)) = entropy P (fun ω => (signalS ω, taskT ω)) :=
    entropy_comp_inj P (fun ω => (signalS ω, taskT ω)) (fun p : S × T => (p.2, p.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
  have e2 : entropy P (fun ω => (signalS ω, rep F ω, taskT ω)) =
      entropy P (fun ω => (rep F ω, taskT ω, signalS ω)) :=
    entropy_comp_inj P (fun ω => (rep F ω, taskT ω, signalS ω)) (fun p : Zs × T × S => (p.2.2, p.1, p.2.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.2.2 h.1))
  have e3 : entropy P (fun ω => (inputX ω, rep F ω, taskT ω)) =
      entropy P (fun ω => (inputX ω, taskT ω)) :=
    entropy_comp_inj P (fun ω => (inputX ω, taskT ω)) (fun p : X × T => (p.1, F p.1, p.2))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2)
  have e4 : entropy P (fun ω => (inputX ω, signalS ω, rep F ω, taskT ω)) =
      entropy P (fun ω => (inputX ω, signalS ω, taskT ω)) :=
    entropy_comp_inj P (fun ω => (inputX ω, signalS ω, taskT ω))
      (fun p : X × S × T => (p.1, p.2.1, F p.1, p.2.2))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.2))
  have e5 : entropy P (fun ω => (inputX ω, taskT ω, signalS ω)) =
      entropy P (fun ω => (inputX ω, signalS ω, taskT ω)) :=
    entropy_comp_inj P (fun ω => (inputX ω, signalS ω, taskT ω))
      (fun p : X × S × T => (p.1, p.2.2, p.2.1))
      (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.2 h.2.1))
  rw [e1] at hA hC; rw [e2, e3, e4] at hB; rw [e5] at hC
  have hXT : mutualInfo P inputX taskT = entropy P inputX + entropy P taskT -
      entropy P (fun ω => (inputX ω, taskT ω)) := rfl
  have hXS : mutualInfo P inputX signalS = entropy P inputX + entropy P signalS -
      entropy P (fun ω => (inputX ω, signalS ω)) := rfl
  have hFS : mutualInfo P (rep F) signalS = entropy P (rep F) + entropy P signalS -
      entropy P (fun ω => (rep F ω, signalS ω)) := rfl
  have hloss : mutualInfo P inputX taskT - ε ≤ mutualInfo P (rep F) taskT := by
    linarith
  refine ⟨1 - S', ?_, ?_, ?_⟩
  · rw [hbe]; unfold thresh
    have h1 : 1 / (Fintype.card T : ℝ) ≤ S' := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  · rw [hbe2, sub_sub_cancel, div_le_iff₀ hlogm]
    linarith
  · have : Real.exp (-(Real.log 2 + bayesError P (rep Fsup) taskT * Real.log (Fintype.card T : ℝ) + ε))
        ≤ S' := by
      calc _ ≤ Real.exp (Real.log S') := Real.exp_le_exp.2 (by rw [hbe2]; linarith)
        _ = S' := Real.exp_log hSpos
    linarith

end S72H

open SSLMultiView S72E S72N S72F S72G S72M S72H in
theorem solution {X S T Zs : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] [Fintype Zs] [DecidableEq Zs]
    (P : X × S × T → ℝ) (hP : IsPMF P)
    (hZ : ∃ e : X → Zs, Function.Injective e) (hT : 2 ≤ Fintype.card T)
    (ε : ℝ) (hε : MultiViewAssumption P ε)
    (Fsup Fssl Fsslmin : X → Zs) (hsup : IsSupRep P Fsup)
    (hssl : IsSslRep P Fssl) (hsslmin : IsSslMinRep P Fsslmin) :
    (∃ Pbar : ℝ, bayesError P (rep Fssl) taskT = thresh (Fintype.card T) Pbar ∧
      -(Real.log (1 - bayesError P (rep Fsup) taskT) + Real.log 2) / Real.log (Fintype.card T : ℝ) ≤
        Pbar ∧
      Pbar ≤ 1 - Real.exp (-(Real.log 2 +
        bayesError P (rep Fsup) taskT * Real.log (Fintype.card T : ℝ) + ε))) ∧
    (∃ Pbar : ℝ, bayesError P (rep Fsslmin) taskT = thresh (Fintype.card T) Pbar ∧
      -(Real.log (1 - bayesError P (rep Fsup) taskT) + Real.log 2) / Real.log (Fintype.card T : ℝ) ≤
        Pbar ∧
      Pbar ≤ 1 - Real.exp (-(Real.log 2 +
        bayesError P (rep Fsup) taskT * Real.log (Fintype.card T : ℝ) + ε))) := by
  haveI : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨e, he⟩ := hZ
  have hinjT : mutualInfo P (rep e) taskT = mutualInfo P inputX taskT :=
    mi_inj P inputX e he taskT
  have hinjS : mutualInfo P (rep e) signalS = mutualInfo P inputX signalS :=
    mi_inj P inputX e he signalS
  have hsupeq : mutualInfo P (rep Fsup) taskT = mutualInfo P inputX taskT :=
    le_antisymm (dpi P hP inputX Fsup taskT) (hinjT ▸ hsup e)
  exact ⟨part P hP hT ε hε Fsup Fssl hsupeq (hinjS ▸ hssl e),
    part P hP hT ε hε Fsup Fsslmin hsupeq (hinjS ▸ hsslmin.1 e)⟩
