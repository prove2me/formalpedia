-- Prove2me | solution 1 for GoodViews.infomin_optimal_representation
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:55:47.600771+00:00
-- url     : https://prove2.me/submissions/c87e0494-9a93-475b-8393-0dee62daf368

import Mathlib
import Definitions.hex_e6.hex_b7.Def_GoodViews_Basic

open Finset

namespace GoodViews

theorem _root_.solution {S X Y V₁ V₂ Z₁ Z₂ : Type} [Fintype S] [Fintype X]
    [Fintype Y] [Fintype V₁] [Fintype V₂] [Fintype Z₁] [Fintype Z₂]
    (P : S → ℝ) (hP : IsPMF P) (x : S → X) (y : S → Y) (g₁ : X → V₁) (g₂ : X → V₂)
    (hopt : IsOptimalViews P x y g₁ g₂) (f₁ : V₁ → Z₁) (f₂ : V₂ → Z₂)
    (hf₁ : IsMinimalSufficientEncoder P (g₁ ∘ x) (g₂ ∘ x) f₁)
    (hf₂ : IsMinimalSufficientEncoder P (g₂ ∘ x) (g₁ ∘ x) f₂) :
    IsOptimalRep P x y (f₁ ∘ g₁) ∧ IsOptimalRep P x y (f₂ ∘ g₂) := by
  classical
  have sum_law_mul {S α : Type} [Fintype S] [Fintype α] (P : S → ℝ) (X : S → α)
      (F : α → ℝ) : ∑ ω, P ω * F (X ω) = ∑ a, law P X a * F a := by
    classical
    unfold law
    simp only [Finset.sum_mul]
    rw [← Finset.sum_fiberwise Finset.univ X (fun ω => P ω * F (X ω))]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.1 hω).2]
  have law_nonneg {S α : Type} [Fintype S] (P : S → ℝ) (hP : ∀ ω, 0 ≤ P ω) (X : S → α)
      (a : α) : 0 ≤ law P X a := by
    unfold law; exact Finset.sum_nonneg fun ω _ => hP ω
  have le_law {S α : Type} [Fintype S] (P : S → ℝ) (hP : ∀ ω, 0 ≤ P ω) (X : S → α)
      (ω : S) : P ω ≤ law P X (X ω) := by
    classical
    unfold law
    exact Finset.single_le_sum (f := P) (fun ω _ => hP ω)
      (Finset.mem_filter.2 ⟨Finset.mem_univ ω, rfl⟩)
  have entropy_eq {S α : Type} [Fintype S] [Fintype α] (P : S → ℝ) (X : S → α) :
      entropy P X = -∑ ω, P ω * Real.log (law P X (X ω)) := by
    rw [sum_law_mul P X (fun a => Real.log (law P X a))]
    unfold entropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Real.negMulLog]
  have marg {S α γ : Type} [Fintype S] [Fintype α] [Fintype γ] (P : S → ℝ) (A : S → α)
      (C : S → γ) (c : γ) : ∑ a, law P (fun ω => (A ω, C ω)) (a, c) = law P C c := by
    classical
    have h1 : law P C c = ∑ ω, P ω * (if C ω = c then 1 else 0) := by
      unfold law; rw [Finset.sum_filter]; simp
    have h2 := sum_law_mul P (fun ω => (A ω, C ω)) (fun t => if t.2 = c then (1:ℝ) else 0)
    rw [h1, h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have condMutualInfo_nonneg {S α β γ : Type} [Fintype S] [Fintype α] [Fintype β]
      [Fintype γ] (P : S → ℝ) (hP : ∀ ω, 0 ≤ P ω) (A : S → α) (B : S → β) (C : S → γ) :
      0 ≤ condMutualInfo P A B C := by
    set u : S → ℝ := fun ω => law P (fun ω => (A ω, B ω, C ω)) (A ω, B ω, C ω) with hu
    set x : S → ℝ := fun ω => law P (fun ω => (A ω, C ω)) (A ω, C ω) with hx
    set y : S → ℝ := fun ω => law P (fun ω => (B ω, C ω)) (B ω, C ω) with hy
    set c : S → ℝ := fun ω => law P C (C ω) with hc
    have hexp : condMutualInfo P A B C =
        ∑ ω, P ω * (Real.log (u ω) + Real.log (c ω) - Real.log (x ω) - Real.log (y ω)) := by
      unfold condMutualInfo
      rw [entropy_eq P (fun ω => (A ω, C ω)), entropy_eq P (fun ω => (B ω, C ω)),
        entropy_eq P (fun ω => (A ω, B ω, C ω)), entropy_eq P C]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hu, hx, hy, hc]
      ring
    have hpt : ∀ ω, P ω - P ω * (x ω * y ω / (u ω * c ω)) ≤
        P ω * (Real.log (u ω) + Real.log (c ω) - Real.log (x ω) - Real.log (y ω)) := by
      intro ω
      rcases (hP ω).lt_or_eq with h | h
      · have hu0 : 0 < u ω := lt_of_lt_of_le h (le_law P hP _ ω)
        have hx0 : 0 < x ω := lt_of_lt_of_le h (le_law P hP _ ω)
        have hy0 : 0 < y ω := lt_of_lt_of_le h (le_law P hP _ ω)
        have hc0 : 0 < c ω := lt_of_lt_of_le h (le_law P hP _ ω)
        have hz : 0 < x ω * y ω / (u ω * c ω) := by positivity
        have hl := Real.log_le_sub_one_of_pos hz
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul hx0.ne' hy0.ne',
          Real.log_mul hu0.ne' hc0.ne'] at hl
        have h1 : P ω * (x ω * y ω / (u ω * c ω)) - P ω ≥
            P ω * (Real.log (x ω) + Real.log (y ω) - (Real.log (u ω) + Real.log (c ω))) := by
          linarith only [mul_le_mul_of_nonneg_left hl h.le]
        linarith only [h1]
      · rw [← h]; simp
    have hsum : ∑ ω, P ω * (x ω * y ω / (u ω * c ω)) ≤ ∑ ω, P ω := by
      let F : α × β × γ → ℝ := fun t =>
        law P (fun ω => (A ω, C ω)) (t.1, t.2.2) * law P (fun ω => (B ω, C ω)) (t.2.1, t.2.2) /
          (law P (fun ω => (A ω, B ω, C ω)) t * law P C t.2.2)
      have e1 : ∑ ω, P ω * (x ω * y ω / (u ω * c ω)) =
          ∑ t, law P (fun ω => (A ω, B ω, C ω)) t * F t :=
        sum_law_mul P (fun ω => (A ω, B ω, C ω)) F
      have e2 : ∑ t, law P (fun ω => (A ω, B ω, C ω)) t * F t ≤
          ∑ t : α × β × γ, law P (fun ω => (A ω, C ω)) (t.1, t.2.2) *
            law P (fun ω => (B ω, C ω)) (t.2.1, t.2.2) / law P C t.2.2 := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hL := law_nonneg P hP (fun ω => (A ω, B ω, C ω)) t
        have hX : 0 ≤ law P (fun ω => (A ω, C ω)) (t.1, t.2.2) *
            law P (fun ω => (B ω, C ω)) (t.2.1, t.2.2) / law P C t.2.2 := by
          have := law_nonneg P hP (fun ω => (A ω, C ω)) (t.1, t.2.2)
          have := law_nonneg P hP (fun ω => (B ω, C ω)) (t.2.1, t.2.2)
          have := law_nonneg P hP C t.2.2
          positivity
        simp only [F]
        rcases hL.lt_or_eq with h | h
        · rw [mul_div_assoc', mul_div_mul_left _ _ h.ne']
        · rw [← h]; simpa using hX
      have e3 : ∑ t : α × β × γ, law P (fun ω => (A ω, C ω)) (t.1, t.2.2) *
            law P (fun ω => (B ω, C ω)) (t.2.1, t.2.2) / law P C t.2.2 ≤ ∑ ω, P ω := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have : ∀ b : β, ∑ a : α, ∑ c' : γ, law P (fun ω => (A ω, C ω)) (a, c') *
            law P (fun ω => (B ω, C ω)) (b, c') / law P C c' =
            ∑ c' : γ, ∑ a : α, law P (fun ω => (A ω, C ω)) (a, c') *
            law P (fun ω => (B ω, C ω)) (b, c') / law P C c' := fun b => Finset.sum_comm
        simp only [this]
        rw [Finset.sum_comm]
        have h1 : ∀ c' : γ, ∑ b : β, ∑ a : α, law P (fun ω => (A ω, C ω)) (a, c') *
            law P (fun ω => (B ω, C ω)) (b, c') / law P C c' =
            law P C c' * law P C c' / law P C c' := by
          intro c'
          calc _ = (∑ a : α, law P (fun ω => (A ω, C ω)) (a, c')) *
                (∑ b : β, law P (fun ω => (B ω, C ω)) (b, c')) / law P C c' := by
                  rw [Finset.sum_mul_sum, Finset.sum_div, Finset.sum_comm]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.sum_div]
            _ = _ := by rw [marg P A C c', marg P B C c']
        simp only [h1]
        have h2 : ∑ ω, P ω = ∑ c' : γ, law P C c' := by
          have := sum_law_mul P C (fun _ => (1:ℝ)); simpa using this
        rw [h2]
        refine Finset.sum_le_sum fun c' _ => ?_
        rcases (law_nonneg P hP C c').lt_or_eq with h | h
        · rw [mul_div_assoc, div_self h.ne', mul_one]
        · rw [← h]; simp
      exact e1.le.trans (e2.trans e3)
    rw [hexp]
    have := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hpt ω
    rw [Finset.sum_sub_distrib] at this
    linarith only [this, hsum]
  have entropy_comp_eq {S α β : Type} [Fintype S] [Fintype α] [Fintype β] (P : S → ℝ)
      (X : S → α) (Y : S → β) (g : α → β) (h : β → α) (hg : ∀ ω, Y ω = g (X ω))
      (hh : ∀ ω, X ω = h (Y ω)) : entropy P X = entropy P Y := by
    rw [entropy_eq, entropy_eq]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 2
    unfold law
    congr 1
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro e; rw [hg ω', hg ω, e]
    · intro e; rw [hh ω', hh ω, e]
  have cond_zero {S X Y V W : Type} [Fintype S] [Fintype X] [Fintype Y] [Fintype V]
      [Fintype W] (P : S → ℝ) (hP : ∀ ω, 0 ≤ P ω) (x : S → X) (y : S → Y) (g : X → V)
      (g' : X → W) (hf : mutualInfo P (g ∘ x) y = mutualInfo P x y) :
      condMutualInfo P y (g' ∘ x) (g ∘ x) = 0 := by
    have n1 := condMutualInfo_nonneg P hP y (g' ∘ x) (g ∘ x)
    have n2 := condMutualInfo_nonneg P hP y x (fun ω => ((g' ∘ x) ω, (g ∘ x) ω))
    have c1 : entropy P (fun ω => (x ω, (g' ∘ x) ω, (g ∘ x) ω)) = entropy P x :=
      entropy_comp_eq P _ _ (fun t => t.1) (fun a => (a, g' a, g a)) (fun _ => rfl) (fun _ => rfl)
    have c2 : entropy P (fun ω => (y ω, x ω, (g' ∘ x) ω, (g ∘ x) ω)) =
        entropy P (fun ω => (x ω, y ω)) :=
      entropy_comp_eq P _ _ (fun t => (t.2.1, t.1)) (fun t => (t.2, t.1, g' t.1, g t.1))
        (fun _ => rfl) (fun _ => rfl)
    have c3 : entropy P (fun ω => (y ω, (g ∘ x) ω)) = entropy P (fun ω => ((g ∘ x) ω, y ω)) :=
      entropy_comp_eq P _ _ (fun t => (t.2, t.1)) (fun t => (t.2, t.1)) (fun _ => rfl) (fun _ => rfl)
    simp only [condMutualInfo, mutualInfo] at n1 n2 hf ⊢
    linarith only [n1,n2,c1,c2,c3,hf]
  have suff_core {S A B Y Z : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype Y]
      [Fintype Z] (P : S → ℝ) (hP : ∀ ω, 0 ≤ P ω) (a : S → A) (b : S → B) (y : S → Y)
      (F : A → Z) (E1 : mutualInfo P a b = mutualInfo P (F ∘ a) b)
      (E2 : condMutualInfo P y a b = 0) :
      mutualInfo P (F ∘ a) y = mutualInfo P a y := by
    have N1 := condMutualInfo_nonneg P hP a y (F ∘ a)
    have N3 := condMutualInfo_nonneg P hP y (F ∘ a) b
    have N4 := condMutualInfo_nonneg P hP a b (fun ω => ((F ∘ a) ω, y ω))
    have q1 : entropy P (fun ω => (a ω, (F ∘ a) ω)) = entropy P a :=
      entropy_comp_eq P _ _ (fun t => t.1) (fun t => (t, F t)) (fun _ => rfl) (fun _ => rfl)
    have q2 : entropy P (fun ω => (y ω, (F ∘ a) ω)) = entropy P (fun ω => ((F ∘ a) ω, y ω)) :=
      entropy_comp_eq P _ _ (fun t => (t.2, t.1)) (fun t => (t.2, t.1)) (fun _ => rfl) (fun _ => rfl)
    have q3 : entropy P (fun ω => (a ω, y ω, (F ∘ a) ω)) = entropy P (fun ω => (a ω, y ω)) :=
      entropy_comp_eq P _ _ (fun t => (t.1, t.2.1)) (fun t => (t.1, t.2, F t.1)) (fun _ => rfl)
        (fun _ => rfl)
    have q4 : entropy P (fun ω => (a ω, (F ∘ a) ω, y ω)) = entropy P (fun ω => (a ω, y ω)) :=
      entropy_comp_eq P _ _ (fun t => (t.1, t.2.2)) (fun t => (t.1, F t.1, t.2)) (fun _ => rfl)
        (fun _ => rfl)
    have q5 : entropy P (fun ω => (b ω, (F ∘ a) ω, y ω)) =
        entropy P (fun ω => (y ω, (F ∘ a) ω, b ω)) :=
      entropy_comp_eq P _ _ (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
        (fun _ => rfl) (fun _ => rfl)
    have q6 : entropy P (fun ω => (a ω, b ω, (F ∘ a) ω, y ω)) =
        entropy P (fun ω => (y ω, a ω, b ω)) :=
      entropy_comp_eq P _ _ (fun t => (t.2.2.2, t.1, t.2.1)) (fun t => (t.2.1, t.2.2, F t.2.1, t.1))
        (fun _ => rfl) (fun _ => rfl)
    simp only [condMutualInfo, mutualInfo] at N1 N3 N4 E1 E2 ⊢
    linarith only [N1,N3,N4,E1,E2,q1,q2,q3,q4,q5,q6]
  have optimal_views_sufficient_representation {S X Y V₁ V₂ Z₁ Z₂ : Type} [Fintype S]
      [Fintype X] [Fintype Y] [Fintype V₁] [Fintype V₂] [Fintype Z₁] [Fintype Z₂]
      (P : S → ℝ) (hP : IsPMF P) (x : S → X) (y : S → Y) (g₁ : X → V₁) (g₂ : X → V₂)
      (hopt : IsOptimalViews P x y g₁ g₂) (f₁ : V₁ → Z₁) (f₂ : V₂ → Z₂)
      (hf₁ : IsMinimalSufficientEncoder P (g₁ ∘ x) (g₂ ∘ x) f₁)
      (hf₂ : IsMinimalSufficientEncoder P (g₂ ∘ x) (g₁ ∘ x) f₂) :
      IsSufficientStat P (g₁ ∘ x) y f₁ ∧ IsSufficientStat P (g₂ ∘ x) y f₂ :=
    ⟨suff_core P hP.1 (g₁ ∘ x) (g₂ ∘ x) y f₁ hf₁.1 (cond_zero P hP.1 x y g₂ g₁ hopt.1.2),
     suff_core P hP.1 (g₂ ∘ x) (g₁ ∘ x) y f₂ hf₂.1 (cond_zero P hP.1 x y g₁ g₂ hopt.1.1)⟩
  have entropy_fiber_eq {S α β : Type} [Fintype S] [Fintype α] [Fintype β] (P : S → ℝ)
      (X : S → α) (Y : S → β) (H : ∀ ω ω', X ω' = X ω ↔ Y ω' = Y ω) :
      entropy P X = entropy P Y := by
    rw [entropy_eq, entropy_eq]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    congr 2
    unfold law
    congr 1
    ext ω'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact H ω ω'
  have mi_congr {S α α' β : Type} [Fintype S] [Fintype α] [Fintype α'] [Fintype β]
      (P : S → ℝ) (X : S → α) (X' : S → α') (Y : S → β)
      (H : ∀ ω ω', X ω' = X ω ↔ X' ω' = X' ω) :
      mutualInfo P X Y = mutualInfo P X' Y := by
    unfold mutualInfo
    rw [entropy_fiber_eq P X X' H, entropy_fiber_eq P (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y ω))]
    intro ω ω'
    simp only [Prod.mk.injEq]
    rw [H ω ω']
  have mi_comm {S α β : Type} [Fintype S] [Fintype α] [Fintype β] (P : S → ℝ) (X : S → α)
      (Y : S → β) : mutualInfo P X Y = mutualInfo P Y X := by
    unfold mutualInfo
    rw [entropy_comp_eq P (fun ω => (X ω, Y ω)) (fun ω => (Y ω, X ω)) (fun t => (t.2, t.1))
      (fun t => (t.2, t.1)) (fun _ => rfl) (fun _ => rfl)]
    ring
  have dpi {S V U W : Type} [Fintype S] [Fintype V] [Fintype U] [Fintype W] (P : S → ℝ)
      (hP : ∀ ω, 0 ≤ P ω) (v : S → V) (u : S → U) (t : V → W) :
      mutualInfo P (t ∘ v) u ≤ mutualInfo P v u := by
    have N := condMutualInfo_nonneg P hP v u (t ∘ v)
    have q1 : entropy P (fun ω => (v ω, (t ∘ v) ω)) = entropy P v :=
      entropy_comp_eq P _ _ (fun p => p.1) (fun p => (p, t p)) (fun _ => rfl) (fun _ => rfl)
    have q2 : entropy P (fun ω => (u ω, (t ∘ v) ω)) = entropy P (fun ω => ((t ∘ v) ω, u ω)) :=
      entropy_comp_eq P _ _ (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (fun _ => rfl)
        (fun _ => rfl)
    have q3 : entropy P (fun ω => (v ω, u ω, (t ∘ v) ω)) = entropy P (fun ω => (v ω, u ω)) :=
      entropy_comp_eq P _ _ (fun p => (p.1, p.2.1)) (fun p => (p.1, p.2, t p.1)) (fun _ => rfl)
        (fun _ => rfl)
    simp only [condMutualInfo, mutualInfo] at N ⊢
    linarith only [N,q1,q2,q3]
  have exists_rep {X V W : Type} (t : V → W) (v : X → V) :
      ∃ v' : X → V, ∀ ξ ξ', t (v ξ') = t (v ξ) ↔ v' ξ' = v' ξ := by
    let sec : (w : W) → (∃ a, t a = w) → V := fun w h => Classical.choose h
    have hsec : ∀ w h, t (sec w h) = w := fun w h => Classical.choose_spec h
    have hcong : ∀ w1 w2 (h1 : ∃ a, t a = w1) (h2 : ∃ a, t a = w2), w1 = w2 →
        sec w1 h1 = sec w2 h2 := by
      intro w1 w2 h1 h2 e; subst e; rfl
    refine ⟨fun ξ => sec (t (v ξ)) ⟨v ξ, rfl⟩, fun ξ ξ' => ⟨fun e => hcong _ _ _ _ e, fun e => ?_⟩⟩
    have := congrArg t e
    rwa [hsec, hsec] at this
  have min_core {S V U W Y : Type} [Fintype S] [Fintype V] [Fintype U] [Fintype W] [Fintype Y]
      (P : S → ℝ) (hP : ∀ ω, 0 ≤ P ω) (v : S → V) (u : S → U) (y : S → Y) (t : V → W)
      (v' : S → V) (hv' : ∀ ω ω', (t ∘ v) ω' = (t ∘ v) ω ↔ v' ω' = v' ω)
      (hopt' : mutualInfo P v' y = mutualInfo P v y → mutualInfo P v u ≤ mutualInfo P v' u)
      (ht : mutualInfo P (t ∘ v) y = mutualInfo P v y) :
      mutualInfo P v u = mutualInfo P (t ∘ v) u := by
    have e1 := mi_congr P (t ∘ v) v' y hv'
    have e2 := mi_congr P (t ∘ v) v' u hv'
    have h := hopt' (e1.symm.trans ht)
    have := dpi P hP v u t
    linarith only [e2,h,this]
  have optimal_views_minimal_representation {S X Y V₁ V₂ Z₁ Z₂ : Type} [Fintype S]
      [Fintype X] [Fintype Y] [Fintype V₁] [Fintype V₂] [Fintype Z₁] [Fintype Z₂]
      (P : S → ℝ) (hP : IsPMF P) (x : S → X) (y : S → Y) (g₁ : X → V₁) (g₂ : X → V₂)
      (hopt : IsOptimalViews P x y g₁ g₂) (f₁ : V₁ → Z₁) (f₂ : V₂ → Z₂)
      (hf₁ : IsMinimalSufficientEncoder P (g₁ ∘ x) (g₂ ∘ x) f₁)
      (hf₂ : IsMinimalSufficientEncoder P (g₂ ∘ x) (g₁ ∘ x) f₂) :
      IsMinimalSufficientStat P (g₁ ∘ x) y f₁ ∧ IsMinimalSufficientStat P (g₂ ∘ x) y f₂ := by
    have hs := optimal_views_sufficient_representation P hP x y g₁ g₂ hopt f₁ f₂ hf₁ hf₂
    refine ⟨⟨hs.1, ?_⟩, ⟨hs.2, ?_⟩⟩
    · intro W _ t ht
      obtain ⟨g', hg'⟩ := exists_rep t g₁
      apply hf₁.2 W t
      refine min_core P hP.1 (g₁ ∘ x) (g₂ ∘ x) y t (g' ∘ x) (fun ω ω' => hg' (x ω) (x ω'))
        (fun h => hopt.2 g' g₂ ⟨h.trans hopt.1.1, hopt.1.2⟩) ht
    · intro W _ t ht
      obtain ⟨g', hg'⟩ := exists_rep t g₂
      apply hf₂.2 W t
      refine min_core P hP.1 (g₂ ∘ x) (g₁ ∘ x) y t (g' ∘ x) (fun ω ω' => hg' (x ω) (x ω'))
        (fun h => ?_) ht
      have := hopt.2 g₁ g' ⟨hopt.1.1, h.trans hopt.1.2⟩
      rw [mi_comm P (g₁ ∘ x), mi_comm P (g₁ ∘ x)] at this
      exact this
  let post {A : Type} (a : S → A) (u : A) (b : Y) :=
    law P (fun ω => (a ω, y ω)) (u,b) / law P a u
  have score {A : Type} [Fintype A] (a : S → A) :
      mutualInfo P a y = entropy P y + ∑ ω, P ω * Real.log (post a (a ω) (y ω)) := by
    unfold mutualInfo
    rw [entropy_eq P a, entropy_eq P (fun ω => (a ω, y ω))]
    have split : ∀ ω, P ω * Real.log (post a (a ω) (y ω)) =
        P ω * Real.log (law P (fun s => (a s,y s)) (a ω,y ω)) -
        P ω * Real.log (law P a (a ω)) := by
      intro ω
      by_cases hz : P ω = 0
      · simp [hz]
      have pos {B : Type} (q : S → B) : 0 < law P q (q ω) := by
        unfold law
        exact lt_of_lt_of_le (lt_of_le_of_ne (hP.1 ω) (Ne.symm hz))
          (Finset.single_le_sum (f := P) (fun s _ => hP.1 s)
            (Finset.mem_filter.2 ⟨Finset.mem_univ ω,rfl⟩))
      exact (congrArg (P ω * ·) (Real.log_div (pos (fun s => (a s,y s))).ne' (pos a).ne')).trans
        (mul_sub _ _ _)
    simp_rw [split]
    rw [Finset.sum_sub_distrib]
    ring
  have same_score {A B : Type} [Fintype A] [Fintype B] (a : S → A) (b : S → B)
      (h : ∀ ω, P ω ≠ 0 → post a (a ω) (y ω) = post b (b ω) (y ω)) :
      mutualInfo P a y = mutualInfo P b y := by
    rw [score a, score b]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hz : P ω = 0
    · simp [hz]
    · rw [h ω hz]
  have gibbs_eq {A : Type} [Fintype A] (p q : A → ℝ)
      (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hac : ∀ i, 0 < p i → 0 < q i)
      (mass : ∑ i, q i ≤ ∑ i, p i)
      (score_eq : ∑ i, p i * (Real.log (p i) - Real.log (q i)) = 0) :
      ∀ i, p i = q i := by
    let gap i := p i * (Real.log (p i) - Real.log (q i)) - p i + q i
    have strict i (h : p i ≠ q i) : 0 < gap i := by
      rcases (hp i).eq_or_lt with hz | ha
      · have hb : 0 < q i := lt_of_le_of_ne (hq i) (hz.trans_ne h)
        simpa [gap, ← hz] using hb
      have hb := hac i ha
      have hr : q i / p i ≠ 1 := fun e => h ((div_eq_one_iff_eq ha.ne').mp e).symm
      have hl := Real.log_lt_sub_one_of_pos (div_pos hb ha) hr
      rw [Real.log_div hb.ne' ha.ne'] at hl
      have hh := mul_lt_mul_of_pos_right hl ha
      simp only [sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hh
      dsimp [gap]
      linarith only [hh]
    have nn i : 0 ≤ gap i := by
      by_cases e : p i = q i
      · simp [gap, e]
      · exact (strict i e).le
    have hs : ∑ i, gap i ≤ 0 := by
      simp only [gap, Finset.sum_add_distrib, Finset.sum_sub_distrib, score_eq]
      linarith
    intro i
    by_contra h
    exact (not_lt_of_ge hs) ((strict i h).trans_le
      (Finset.single_le_sum (f := gap) (fun j _ => nn j) (Finset.mem_univ i)))
  have row_sum {A : Type} (a : S → A) [Fintype A] (u : A) :
      ∑ b, law P (fun s => (a s, y s)) (u,b) = law P a u := by
    have h1 : law P a u = ∑ s, P s * (if a s = u then 1 else 0) := by
      unfold law; rw [Finset.sum_filter]; simp
    rw [h1, sum_law_mul P (fun s => (a s,y s)) (fun t => if t.1 = u then 1 else 0),
      Fintype.sum_prod_type]
    simp
  have law_nn {A : Type} (a : S → A) (u : A) : 0 ≤ law P a u :=
    Finset.sum_nonneg fun s _ => hP.1 s
  have mono_law {A B : Type} (a : S → A) (b : S → B) (u : A) (v : B)
      (h : ∀ s, a s = u → b s = v) : law P a u ≤ law P b v := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h s (Finset.mem_filter.1 hs).2⟩
    · exact fun s _ _ => hP.1 s
  have posterior_eq {A : Type} [Fintype A] (g : X → A) (hg : IsSufficientStat P x y g)
      (u : X) (hu : 0 < law P x u) (b : Y) : post x u b = post (g ∘ x) (g u) b := by
    let J := fun s => (x s,y s)
    let p := law P J
    let q := fun t : X × Y => law P x t.1 * post (g ∘ x) (g t.1) t.2
    have abscont (t : X × Y) (ht : 0 < p t) :
        0 < law P x t.1 ∧ 0 < law P (g ∘ x) (g t.1) ∧
        0 < law P (fun s => ((g ∘ x) s,y s)) (g t.1,t.2) := by
      exact ⟨ht.trans_le (mono_law J x _ _ fun s e => congrArg Prod.fst e),
        ht.trans_le (mono_law J (g ∘ x) _ _ fun s e => congrArg (fun z : X × Y => g z.1) e),
        ht.trans_le (mono_law J _ _ _ fun s e => congrArg (fun z : X × Y => (g z.1,z.2)) e)⟩
    have mass : ∑ t, q t ≤ ∑ t, p t := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro a _
      simp only [q, post, ← Finset.mul_sum, ← Finset.sum_div, p, J, row_sum]
      by_cases hz : law P (g ∘ x) (g a) = 0
      · simpa [hz] using law_nn x a
      · simp [hz]
    have logdiff : ∑ t, p t * (Real.log (p t) - Real.log (q t)) = 0 := by
      have e := hg
      unfold IsSufficientStat at e
      rw [score, score] at e
      have d := sub_eq_zero.mpr (add_left_cancel e).symm
      rw [← Finset.sum_sub_distrib] at d
      let F := fun t : X × Y => Real.log (post x t.1 t.2) - Real.log (post (g ∘ x) (g t.1) t.2)
      have e' : ∑ s, P s * F (J s) = 0 := by simpa [F, J, mul_sub] using d
      rw [sum_law_mul] at e'
      rw [← e']
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hz : p t = 0
      · simp [← show p t = law P J t from rfl, hz]
      have ⟨hm,hg',hj⟩ := abscont t (lt_of_le_of_ne (law_nn J t) (Ne.symm hz))
      change p t * (_ - Real.log (law P x t.1 * _)) = p t * (Real.log (p t / law P x t.1) - _)
      rw [Real.log_mul hm.ne' (div_pos hj hg').ne', Real.log_div hz hm.ne']
      ring
    have eq := gibbs_eq p q (law_nn J) (fun t => mul_nonneg (law_nn _ _) (div_nonneg (law_nn _ _) (law_nn _ _)))
      (fun t ht => let ⟨hm,hg',hj⟩ := abscont t ht; mul_pos hm (div_pos hj hg')) mass logdiff (u,b)
    exact (div_eq_iff hu.ne').2 (eq.trans (mul_comm _ _))
  have regroup {A B : Type} [Fintype A] (a : S → A) (f : A → B) (v : B) :
      law P (f ∘ a) v = ∑ u, if f u = v then law P a u else 0 := by
    have e := sum_law_mul P a (fun u => if f u = v then (1:ℝ) else 0)
    simpa [law, Finset.sum_filter, Function.comp_def, mul_ite] using e
  have forget {A : Type} [Fintype A] (r : X → A) (k : A → Y → ℝ)
      (hk : ∀ u, 0 < law P x u → post x u = k (r u)) : IsSufficientStat P x y r := by
    apply same_score
    intro s hs
    have single (a : S → X) : P s ≤ law P a (a s) :=
      Finset.single_le_sum (f := P) (fun i _ => hP.1 i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    have hu := (lt_of_le_of_ne (hP.1 s) (Ne.symm hs)).trans_le (single x)
    let v := r (x s)
    let b := y s
    have hv : 0 < law P (r ∘ x) v := hu.trans_le (mono_law x _ _ _ fun i e => congrArg r e)
    have hJ := regroup (fun i => (x i,y i)) (fun z : X × Y => (r z.1,z.2)) (v,b)
    change law P (fun i => ((r ∘ x) i,y i)) (v,b) = _ at hJ
    rw [Fintype.sum_prod_type] at hJ
    change law P _ (v,b) / law P (r ∘ x) v = post x (x s) b
    rw [div_eq_iff hv.ne', hJ, regroup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases eu : r u = v
    · simp only [Prod.mk.injEq, eu, true_and, if_true, Finset.sum_ite_eq', Finset.mem_univ]
      by_cases h : law P x u = 0
      · have z := mono_law (fun i => (x i,y i)) x (u,b) u fun _ e => congrArg Prod.fst e
        rw [h] at z
        simp [h, le_antisymm z (law_nn _ _)]
      · have same : post x u b = post x (x s) b := by
          rw [hk u (lt_of_le_of_ne (law_nn _ _) (Ne.symm h)), hk _ hu, eu]
        exact (div_eq_iff h).mp same
    · simp [eu]
  have transfer {V : Type} [Fintype V] (g : X → V) (hg : IsSufficientStat P x y g)
      (W : Type) [Fintype W] (t : X → W) (ht : IsSufficientStat P x y t) :
      ∃ r : V → W, IsSufficientStat P (g ∘ x) y r ∧ entropy P (r ∘ g ∘ x) ≤ entropy P (t ∘ x) := by
    have ns : Nonempty S := by
      by_contra h
      haveI : IsEmpty S := not_nonempty_iff.mp h
      simpa using hP.2
    letI : Nonempty W := ns.map (t ∘ x)
    let chooseW := Function.invFun (post (t ∘ x))
    let r := chooseW ∘ post (g ∘ x)
    have eqv u (hu : 0 < law P x u) : post x u = post (g ∘ x) (g u) := funext (posterior_eq g hg u hu)
    have eqt u (hu : 0 < law P x u) : post x u = post (t ∘ x) (t u) := funext (posterior_eq t ht u hu)
    refine ⟨r, (forget (r ∘ g) (post (t ∘ x)) ?_).trans hg.symm, ?_⟩
    · intro u hu
      change post x u = post (t ∘ x) (chooseW (post (g ∘ x) (g u)))
      rw [← eqv u hu, eqt u hu]
      exact (Function.invFun_eq ⟨t u, rfl⟩).symm
    · rw [entropy_eq, entropy_eq, neg_le_neg_iff]
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : P s = 0
      · simp [hs]
      have pos i (hi : P i ≠ 0) : 0 < law P x (x i) :=
        (lt_of_le_of_ne (hP.1 i) (Ne.symm hi)).trans_le (Finset.single_le_sum (f := P)
          (fun j _ => hP.1 j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
      have eqr i (hi : P i ≠ 0) : r (g (x i)) = chooseW (post (t ∘ x) (t (x i))) :=
        congrArg chooseW ((eqv _ (pos i hi)).symm.trans (eqt _ (pos i hi)))
      apply mul_le_mul_of_nonneg_left _ (hP.1 s)
      apply Real.log_le_log
      · exact (lt_of_le_of_ne (hP.1 s) (Ne.symm hs)).trans_le (Finset.single_le_sum (f := P)
          (fun j _ => hP.1 j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
      · unfold law
        simp only [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : P i = 0
        · simp [hi]
        by_cases e : t (x i) = t (x s)
        · have e' := (eqr i hi).trans ((congrArg (fun z => chooseW (post (t ∘ x) z)) e).trans (eqr s hs).symm)
          simp [Function.comp_apply, e, e']
        · simp [Function.comp_apply, e]
          split <;> simp [hP.1]
  have graph {A B : Type} [Fintype A] [Fintype B] (a : S → A) (f : A → B) :
      mutualInfo P (f ∘ a) a = entropy P (f ∘ a) := by
    unfold mutualInfo
    rw [entropy_comp_eq P (fun ω => ((f ∘ a) ω, a ω)) a Prod.snd (fun z => (f z,z)) (fun _ => rfl) (fun _ => rfl)]
    ring
  have lift_min {V Z : Type} [Fintype V] [Fintype Z] (g : X → V) (f : V → Z)
      (hfeas : mutualInfo P (g ∘ x) y = mutualInfo P x y)
      (hmv : IsMinimalSufficientStat P (g ∘ x) y f)
      (transfer : ∀ (W : Type) [Fintype W] (t : X → W), IsSufficientStat P x y t →
        ∃ r : V → W, IsSufficientStat P (g ∘ x) y r ∧ entropy P (r ∘ g ∘ x) ≤ entropy P (t ∘ x)) :
      IsOptimalRep P x y (f ∘ g) := by
    refine ⟨hmv.1.trans hfeas, ?_⟩
    intro W _ t ht
    obtain ⟨r, hr, he⟩ := transfer W t ht
    have h := hmv.2 W r hr
    rw [graph, graph] at h ⊢
    exact h.trans he

  have hm := optimal_views_minimal_representation P hP x y g₁ g₂ hopt f₁ f₂ hf₁ hf₂
  exact ⟨lift_min g₁ f₁ hopt.1.1 hm.1 (transfer g₁ hopt.1.1),
    lift_min g₂ f₂ hopt.1.2 hm.2 (transfer g₂ hopt.1.2)⟩

end GoodViews
