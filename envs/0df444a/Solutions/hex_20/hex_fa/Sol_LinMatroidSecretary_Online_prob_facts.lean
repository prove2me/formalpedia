-- Prove2me | solution 1 for LinMatroidSecretary.Online.prob_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:03:39.665053+00:00
-- url     : https://prove2.me/submissions/b8ff04cf-76ba-49c8-a8dd-f2df2a011fc2

import Mathlib
import Definitions.hex_6f.hex_5f.Def_LinMatroidSecretary_Online_Setting

open LinMatroidSecretary.Online Finset

set_option linter.unusedSectionVars false

namespace PRB
open Classical

variable {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]

noncomputable def fac (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool)
    (t : Fin n) : ℝ :=
  if b t then acceptProb π v σ b t else 1 - acceptProb π v σ b t

noncomputable def Pm (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool)
    (m : ℕ) : ℝ :=
  ∏ t : Fin n, if (t : ℕ) < m then fac π v σ b t else 1

noncomputable def Im (b : Fin n → Bool) (m : ℕ) : ℝ :=
  if ∀ t : Fin n, m ≤ (t : ℕ) → b t = false then 1 else 0

lemma acc_congr_b (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (b b' : Fin n → Bool)
    (t : Fin n) (h : ∀ s : Fin n, (s : ℕ) < t → b s = b' s) :
    acceptProb π v σ b t = acceptProb π v σ b' t := by
  have : pastDec b t = pastDec b' t := by
    funext j
    exact h ⟨j.val, by omega⟩ j.isLt
  unfold acceptProb
  rw [this]

lemma acc_congr_σ (π : Policy n d F) (v : R → Fin d → F) (σ σ' : Fin n ≃ R) (b : Fin n → Bool)
    (t : Fin n) (h : ∀ s : Fin n, (s : ℕ) ≤ t → σ s = σ' s) :
    acceptProb π v σ b t = acceptProb π v σ' b t := by
  have h1 : obsVecs v σ t = obsVecs v σ' t := by
    funext j
    simp only [obsVecs]
    rw [h _ (by have := j.isLt; simp only; omega)]
  have h2 : obsCmp σ t = obsCmp σ' t := by
    funext i j
    simp only [obsCmp]
    rw [h _ (by have := j.isLt; simp only; omega), h _ (by have := i.isLt; simp only; omega)]
  unfold acceptProb
  rw [h1, h2]

lemma fac_update_lt (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool)
    (m t : Fin n) (c : Bool) (ht : (t : ℕ) < m) :
    fac π v σ (Function.update b m c) t = fac π v σ b t := by
  have hne : t ≠ m := fun h => by subst h; omega
  unfold fac
  rw [Function.update_of_ne hne,
    acc_congr_b π v σ (Function.update b m c) b t (fun s hs => by
      have : s ≠ m := fun h => by subst h; omega
      rw [Function.update_of_ne this])]

lemma Pm_update (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool)
    (m : Fin n) (c : Bool) :
    Pm π v σ (Function.update b m c) m = Pm π v σ b m := by
  unfold Pm
  refine Finset.prod_congr rfl (fun t _ => ?_)
  split_ifs with h
  · exact fac_update_lt π v σ b m t c h
  · rfl

lemma Pm_succ (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool)
    (m : Fin n) :
    Pm π v σ b ((m : ℕ) + 1) = Pm π v σ b m * fac π v σ b m := by
  unfold Pm
  have : ∀ t : Fin n, (if (t : ℕ) < (m : ℕ) + 1 then fac π v σ b t else 1) =
      (if (t : ℕ) < m then fac π v σ b t else 1) * (if t = m then fac π v σ b t else 1) := by
    intro t
    by_cases h1 : (t : ℕ) < m
    · have : t ≠ m := fun h => by subst h; omega
      simp [h1, this, show (t : ℕ) < m + 1 by omega]
    · by_cases h2 : t = m
      · subst h2; simp
      · have : ¬ (t : ℕ) < m + 1 := fun h => h2 (Fin.ext (by omega))
        simp [h1, h2, this]
  rw [Finset.prod_congr rfl (fun t _ => this t), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

lemma Pm_n (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool) :
    Pm π v σ b n = runProb π v σ b := by
  unfold Pm runProb
  refine Finset.prod_congr rfl (fun t _ => ?_)
  simp [t.isLt, fac]

lemma Im_n (b : Fin n → Bool) : Im b n = 1 := by
  unfold Im
  rw [if_pos]
  intro t ht
  exact absurd t.isLt (by omega)

lemma Im_update_succ (b : Fin n → Bool) (m : Fin n) (c : Bool) :
    Im (Function.update b m c) ((m : ℕ) + 1) = Im b ((m : ℕ) + 1) := by
  unfold Im
  have : (∀ t : Fin n, (m : ℕ) + 1 ≤ (t : ℕ) → Function.update b m c t = false) ↔
      (∀ t : Fin n, (m : ℕ) + 1 ≤ (t : ℕ) → b t = false) := by
    constructor <;> intro h t ht <;> have := h t ht <;>
      have hne : t ≠ m := (fun h => by subst h; omega)
    · rwa [Function.update_of_ne hne] at this
    · rwa [Function.update_of_ne hne]
  by_cases h : ∀ t : Fin n, (m : ℕ) + 1 ≤ (t : ℕ) → b t = false
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]

lemma Im_false (b : Fin n → Bool) (m : Fin n) (hb : b m = false) :
    Im b m = Im b ((m : ℕ) + 1) := by
  unfold Im
  have : (∀ t : Fin n, (m : ℕ) ≤ (t : ℕ) → b t = false) ↔
      (∀ t : Fin n, (m : ℕ) + 1 ≤ (t : ℕ) → b t = false) := by
    constructor
    · intro h t ht; exact h t (by omega)
    · intro h t ht
      by_cases e : t = m
      · subst e; exact hb
      · exact h t (by have : (t : ℕ) ≠ m := fun h' => e (Fin.ext h'); omega)
  by_cases h : ∀ t : Fin n, (m : ℕ) ≤ (t : ℕ) → b t = false
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

lemma Im_true (b : Fin n → Bool) (m : Fin n) (hb : b m = true) : Im b m = 0 := by
  unfold Im
  rw [if_neg]
  intro h
  have := h m le_rfl
  rw [hb] at this
  exact Bool.noConfusion this

lemma sum_split (m : Fin n) (h : (Fin n → Bool) → ℝ) :
    ∑ b, h b = ∑ b, (if b m = false then h b + h (Function.update b m true) else 0) := by
  have e1 : ∑ b, h b = ∑ b, ((if b m = false then h b else 0) + (if b m = true then h b else 0)) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    cases hb : b m <;> simp
  let τ : (Fin n → Bool) → (Fin n → Bool) := fun b => Function.update b m (!(b m))
  have hτ : Function.Involutive τ := by
    intro b
    simp only [τ]
    funext t
    by_cases ht : t = m
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  have e2 : ∑ b, (if b m = true then h b else 0) =
      ∑ b, (if b m = false then h (Function.update b m true) else 0) := by
    rw [← Equiv.sum_comp hτ.toPerm (fun b => if b m = true then h b else 0)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [Function.Involutive.coe_toPerm, τ, Function.update_self]
    cases hb : b m <;> simp
  rw [e1, Finset.sum_add_distrib, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  split_ifs <;> simp

lemma step (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (m : Fin n)
    (g : (Fin n → Bool) → ℝ) :
    ∑ b, g b * Pm π v σ b ((m : ℕ) + 1) * Im b ((m : ℕ) + 1) =
      ∑ b, (g (Function.update b m true) * acceptProb π v σ b m +
        g (Function.update b m false) * (1 - acceptProb π v σ b m)) * Pm π v σ b m * Im b m := by
  rw [sum_split m]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : b m = false
  · rw [if_pos hb]
    have hbf : Function.update b m false = b := by
      rw [← hb]; exact Function.update_eq_self m b
    have hacc : acceptProb π v σ (Function.update b m true) m = acceptProb π v σ b m :=
      acc_congr_b π v σ _ _ m (fun s hs => by
        have : s ≠ m := fun h => by subst h; omega
        rw [Function.update_of_ne this])
    rw [hbf, Pm_succ, Pm_succ, Pm_update, Im_update_succ, Im_false b m hb]
    simp only [fac, Function.update_self, hb, hacc]
    simp only [Bool.false_eq_true, if_false, if_true]
    ring
  · have hb' : b m = true := by simpa using hb
    rw [if_neg hb, Im_true b m hb']
    ring

theorem marg (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) :
    ∀ k m : ℕ, m + k = n → ∀ g : (Fin n → Bool) → ℝ,
      (∀ b b', (∀ t : Fin n, (t : ℕ) < m → b t = b' t) → g b = g b') →
      ∑ b, g b * runProb π v σ b = ∑ b, g b * Pm π v σ b m * Im b m := by
  intro k
  induction k with
  | zero =>
    intro m hm g _
    simp only [Nat.add_zero] at hm
    subst hm
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Pm_n, Im_n, mul_one]
  | succ k ih =>
    intro m hm g hg
    have hmn : m < n := by omega
    let mm : Fin n := ⟨m, hmn⟩
    rw [ih (m + 1) (by omega) g (fun b b' h => hg b b' (fun t ht => h t (by omega)))]
    have := step π v σ mm g
    simp only [mm] at this
    rw [this]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have h1 : g (Function.update b mm true) = g b := hg _ _ (fun t ht => by
      have : t ≠ mm := fun h => by subst h; simp [mm] at ht
      rw [Function.update_of_ne this])
    have h2 : g (Function.update b mm false) = g b := hg _ _ (fun t ht => by
      have : t ≠ mm := fun h => by subst h; simp [mm] at ht
      rw [Function.update_of_ne this])
    simp only [mm] at h1 h2
    rw [h1, h2]
    ring

lemma total (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) :
    ∑ b : Fin n → Bool, runProb π v σ b = 1 := by
  have := marg π v σ n 0 (by omega) (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul] at this
  rw [this]
  have hP : ∀ b, Pm π v σ b 0 = 1 := fun b => by simp [Pm]
  simp only [hP, one_mul, Im]
  have : ∀ b : Fin n → Bool, (∀ t : Fin n, 0 ≤ (t : ℕ) → b t = false) ↔ b = fun _ => false := by
    intro b
    constructor
    · intro h; funext t; exact h t (Nat.zero_le _)
    · rintro rfl t _; rfl
  simp only [this]
  simp


noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ite_eq_ind (P : Prop) [Decidable P] (r : ℝ) : (if P then r else 0) = ind P * r := by
  unfold ind; split_ifs <;> simp

lemma prob_eq (π : Policy n d F) (v : R → Fin d → F) (A : (Fin n ≃ R) → (Fin n → Bool) → Prop) :
    prob π v A = (n.factorial : ℝ)⁻¹ * ∑ σ, ∑ b, ind (A σ b) * runProb π v σ b := by
  unfold prob
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [ite_eq_ind]

lemma fresh_σ (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (t : Fin n)
    (A : (Fin n → Bool) → Prop) (hA : ∀ b b', (∀ s : Fin n, s < t → b s = b' s) → (A b ↔ A b'))
    (c : ℝ) (hc : ∀ b, A b → acceptProb π v σ b t = c) (β : Bool) :
    ∑ b, ind (A b ∧ b t = β) * runProb π v σ b =
      (if β then c else 1 - c) * ∑ b, ind (A b) * runProb π v σ b := by
  have hk1 : ((t : ℕ) + 1) + (n - ((t : ℕ) + 1)) = n := by have := t.isLt; omega
  have hk0 : (t : ℕ) + (n - (t : ℕ)) = n := by have := t.isLt; omega
  rw [marg π v σ _ _ hk1 (fun b => ind (A b ∧ b t = β)) (fun b b' h => by
      have e1 : A b ↔ A b' := hA b b' (fun s hs => h s (by have : (s : ℕ) < t := hs; omega))
      have e2 : b t = b' t := h t (by omega)
      show ind (A b ∧ b t = β) = ind (A b' ∧ b' t = β)
      rw [show (A b ∧ b t = β) = (A b' ∧ b' t = β) from propext (and_congr e1 (by rw [e2]))]),
    marg π v σ _ _ hk0 (fun b => ind (A b)) (fun b b' h => by
      have e1 : A b ↔ A b' := hA b b' (fun s hs => h s hs)
      show ind (A b) = ind (A b')
      rw [propext e1]),
    step, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hu : ∀ β', A (Function.update b t β') ↔ A b := fun β' => hA _ _ (fun s hs => by
    have : s ≠ t := ne_of_lt hs
    rw [Function.update_of_ne this])
  simp only [hu, Function.update_self]
  by_cases hAb : A b
  · rw [hc b hAb]
    cases β <;> simp [ind, hAb] <;> ring
  · simp [ind, hAb]

lemma total_ind (π : Policy n d F) (v : R → Fin d → F) (σ : Fin n ≃ R) (P : Prop) :
    ∑ b, ind P * runProb π v σ b = ind P := by
  rw [← Finset.mul_sum, total, mul_one]

noncomputable def swapE (e e' : R) : (Fin n ≃ R) ≃ (Fin n ≃ R) where
  toFun σ := σ.trans (Equiv.swap e e')
  invFun σ := σ.trans (Equiv.swap e e')
  left_inv σ := by ext; simp
  right_inv σ := by ext; simp

lemma swapE_apply (e e' : R) (σ : Fin n ≃ R) (t : Fin n) :
    (swapE e e' σ) t = Equiv.swap e e' (σ t) := rfl

lemma prefixSet_swap (e e' : R) (σ : Fin n ≃ R) (m : ℕ) :
    prefixSet (swapE e e' σ) m = (prefixSet σ m).image (Equiv.swap e e') := by
  unfold prefixSet
  rw [Finset.image_image]
  rfl

lemma image_swap_eq_iff (e e' : R) (Y P : Finset R) (he : e ∉ Y) (he' : e' ∉ Y) :
    P.image (Equiv.swap e e') = Y ↔ P = Y := by
  have hY : Y.image (Equiv.swap e e') = Y := by
    conv_rhs => rw [← Finset.image_id (s := Y)]
    refine Finset.image_congr (fun x hx => ?_)
    have h1 : x ≠ e := fun h => he (h ▸ hx)
    have h2 : x ≠ e' := fun h => he' (h ▸ hx)
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  constructor
  · intro h
    have : (P.image (Equiv.swap e e')).image (Equiv.swap e e') = P := by
      rw [Finset.image_image]
      have : (Equiv.swap e e') ∘ (Equiv.swap e e') = id := by funext x; simp
      rw [this, Finset.image_id]
    rw [← this, h, hY]
  · rintro rfl; exact hY

lemma not_mem_prefix (σ : Fin n ≃ R) (m : ℕ) (hm : m < n) : σ ⟨m, hm⟩ ∉ prefixSet σ m := by
  unfold prefixSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
  intro t ht h
  have := σ.injective h
  subst this
  simp at ht

lemma mem_prefix (σ : Fin n ≃ R) (m : ℕ) (t : Fin n) (ht : (t : ℕ) < m) : σ t ∈ prefixSet σ m := by
  unfold prefixSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨t, ht, rfl⟩

lemma prefix_succ (σ : Fin n ≃ R) (m : ℕ) (hm : m < n) :
    prefixSet σ (m + 1) = insert (σ ⟨m, hm⟩) (prefixSet σ m) := by
  ext x
  simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h : (t : ℕ) < m
    · exact Or.inr ⟨t, h, rfl⟩
    · left; congr 1; ext; simp; omega
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨⟨m, hm⟩, by simp, rfl⟩
    · exact ⟨t, by omega, rfl⟩

lemma prob_and_sum (π : Policy n d F) (v : R → Fin d → F) (P : (Fin n ≃ R) → Prop)
    (B : (Fin n ≃ R) → (Fin n → Bool) → Prop) :
    prob π v (fun σ b => P σ ∧ B σ b) =
      (n.factorial : ℝ)⁻¹ * ∑ σ, ind (P σ) * ∑ b, ind (B σ b) * runProb π v σ b := by
  rw [prob_eq]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases h1 : P σ <;> by_cases h2 : B σ b <;> simp [ind, h1, h2]

lemma uniform_next (hR : Fintype.card R = n) (π : Policy n d F) (v : R → Fin d → F)
    (m : ℕ) (hm : m < n) (Y : Finset R) (hY : Y.card = m) (e : R) (he : e ∉ Y)
    (B : (Fin n ≃ R) → (Fin n → Bool) → Prop)
    (hB : ∀ σ σ' b b', (∀ t : Fin n, (t : ℕ) < m → σ t = σ' t ∧ b t = b' t) → (B σ b ↔ B σ' b')) :
    prob π v (fun σ b => prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e ∧ B σ b) =
      1 / ((n : ℝ) - m) * prob π v (fun σ b => prefixSet σ m = Y ∧ B σ b) := by
  set Φ : (Fin n ≃ R) → ℝ := fun σ => ∑ b, ind (B σ b) * runProb π v σ b with hΦ
  have hk : m + (n - m) = n := by omega
  have Φcongr : ∀ σ σ', (∀ t : Fin n, (t : ℕ) < m → σ t = σ' t) → Φ σ = Φ σ' := by
    intro σ σ' h
    simp only [hΦ]
    rw [marg π v σ _ _ hk (fun b => ind (B σ b)) (fun b b' hb => by
        simp only [ind, hB σ σ b b' (fun t ht => ⟨rfl, hb t ht⟩)]),
      marg π v σ' _ _ hk (fun b => ind (B σ' b)) (fun b b' hb => by
        simp only [ind, hB σ' σ' b b' (fun t ht => ⟨rfl, hb t ht⟩)])]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have e1 : B σ b ↔ B σ' b := hB σ σ' b b (fun t ht => ⟨h t ht, rfl⟩)
    have e2 : Pm π v σ b m = Pm π v σ' b m := by
      unfold Pm
      refine Finset.prod_congr rfl (fun t _ => ?_)
      split_ifs with ht
      · unfold fac
        rw [acc_congr_σ π v σ σ' b t (fun s hs => h s (by omega))]
      · rfl
    rw [e1, e2]
  let S : R → ℝ := fun e => ∑ σ, ind (prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e) * Φ σ
  have hS : ∀ e e', e ∉ Y → e' ∉ Y → S e = S e' := by
    intro e e' he he'
    simp only [S]
    rw [← Equiv.sum_comp (swapE e e') (fun σ => ind (prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e') * Φ σ)]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [prefixSet_swap, image_swap_eq_iff e e' Y _ he he', swapE_apply]
    by_cases hP : prefixSet σ m = Y
    · have hc : Equiv.swap e e' (σ ⟨m, hm⟩) = e' ↔ σ ⟨m, hm⟩ = e := by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      have hΦe : Φ (swapE e e' σ) = Φ σ := Φcongr _ _ (fun t ht => by
        rw [swapE_apply]
        have hmem : σ t ∈ Y := hP ▸ mem_prefix σ m t ht
        exact Equiv.swap_apply_of_ne_of_ne (fun h => he (h ▸ hmem)) (fun h => he' (h ▸ hmem)))
      rw [hc, hΦe]
    · simp [ind, hP]
  have hsum : ∑ e' ∈ Yᶜ, S e' = ∑ σ, ind (prefixSet σ m = Y) * Φ σ := by
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    by_cases hP : prefixSet σ m = Y
    · have hmem : σ ⟨m, hm⟩ ∈ Yᶜ := by
        rw [Finset.mem_compl, ← hP]; exact not_mem_prefix σ m hm
      rw [Finset.sum_eq_single_of_mem _ hmem (fun e' _ hne => by
        simp [ind, Ne.symm hne])]
      simp [ind, hP]
    · simp [ind, hP]
  have hconst : ∑ e' ∈ Yᶜ, S e' = ((n : ℝ) - m) * S e := by
    rw [Finset.sum_congr rfl (fun e' he'' => hS e' e (Finset.mem_compl.1 he'') he),
      Finset.sum_const, Finset.card_compl, hR, hY, nsmul_eq_mul, Nat.cast_sub hm.le]
  rw [show (fun σ b => prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e ∧ B σ b) =
      (fun σ b => (prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e) ∧ B σ b) from by
        funext σ b; exact propext and_assoc.symm]
  rw [prob_and_sum π v (fun σ => prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e) B,
    prob_and_sum π v (fun σ => prefixSet σ m = Y) B]
  have : ∑ σ, ind (prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e) * Φ σ = S e := rfl
  simp only [hΦ] at this ⊢
  rw [this, ← hsum, hconst]
  have hnm : (n : ℝ) - m ≠ 0 := by
    have : (m : ℝ) < n := by exact_mod_cast hm
    linarith
  field_simp


lemma fresh (π : Policy n d F) (v : R → Fin d → F) (t : Fin n)
    (A : (Fin n ≃ R) → (Fin n → Bool) → Prop)
    (hA : ∀ σ b b', (∀ s : Fin n, s < t → b s = b' s) → (A σ b ↔ A σ b'))
    (c : ℝ) (hc : ∀ σ b, A σ b → acceptProb π v σ b t = c) (β : Bool) :
    prob π v (fun σ b => A σ b ∧ b t = β) = (if β then c else 1 - c) * prob π v A := by
  rw [prob_eq, prob_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [fresh_σ π v σ t (A σ) (hA σ) c (hc σ) β]
  ring

lemma card_perm (hR : Fintype.card R = n) : Fintype.card (Fin n ≃ R) = n.factorial := by
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hR).symm, Fintype.card_fin]

lemma sigma_pos (hR : Fintype.card R = n) (π : Policy n d F) (v : R → Fin d → F) (t : Fin n)
    (e : R) : prob π v (fun σ _ => σ t = e) = 1 / (n : ℝ) := by
  rw [prob_eq]
  simp only [total_ind]
  let N : R → ℝ := fun e => ∑ σ : Fin n ≃ R, ind (σ t = e)
  have hN : ∀ e e', N e = N e' := by
    intro e e'
    simp only [N]
    rw [← Equiv.sum_comp (swapE e e') (fun σ => ind (σ t = e'))]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [swapE_apply]
    have : Equiv.swap e e' (σ t) = e' ↔ σ t = e := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    rw [propext this]
  have hsum : ∑ e', N e' = (n.factorial : ℝ) := by
    simp only [N]
    rw [Finset.sum_comm]
    have : ∀ σ : Fin n ≃ R, ∑ e', ind (σ t = e') = 1 := by
      intro σ
      rw [Finset.sum_eq_single_of_mem (σ t) (Finset.mem_univ _) (fun e' _ hne => by
        simp [ind, Ne.symm hne])]
      simp [ind]
    simp only [this, Finset.sum_const, Finset.card_univ, card_perm hR, nsmul_eq_mul, mul_one]
  have hall : ∑ e', N e' = (n : ℝ) * N e := by
    rw [Finset.sum_congr rfl (fun e' _ => hN e' e), Finset.sum_const, Finset.card_univ, hR,
      nsmul_eq_mul]
  have : ∑ σ : Fin n ≃ R, ind (σ t = e) = N e := rfl
  rw [this]
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := by have := t.isLt; omega
    exact_mod_cast this.ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hNe : N e = (n.factorial : ℝ) / n := by
    rw [eq_div_iff hn, mul_comm, ← hall, hsum]
  rw [hNe]
  field_simp

lemma prob_sum_ind (π : Policy n d F) (v : R → Fin d → F)
    (A : (Fin n ≃ R) → (Fin n → Bool) → Prop) (A' : R → (Fin n ≃ R) → (Fin n → Bool) → Prop)
    (s : Finset R) (h : ∀ σ b, ind (A σ b) = ∑ e ∈ s, ind (A' e σ b)) :
    prob π v A = ∑ e ∈ s, prob π v (A' e) := by
  simp only [prob_eq]
  rw [← Finset.mul_sum]
  congr 1
  simp only [h, Finset.sum_mul]
  calc ∑ σ, ∑ b, ∑ e ∈ s, ind (A' e σ b) * runProb π v σ b
      = ∑ σ, ∑ e ∈ s, ∑ b, ind (A' e σ b) * runProb π v σ b :=
        Finset.sum_congr rfl (fun σ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

lemma prefix_count (hR : Fintype.card R = n) (π : Policy n d F) (v : R → Fin d → F) :
    ∀ m : ℕ, m ≤ n → ∀ Y : Finset R, Y.card = m →
      prob π v (fun σ _ => prefixSet σ m = Y) =
        ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) / (n.factorial : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro _ Y hY
    rw [Finset.card_eq_zero] at hY
    subst hY
    have h0 : ∀ σ : Fin n ≃ R, prefixSet σ 0 = ∅ := by
      intro σ; unfold prefixSet; simp
    rw [prob_eq]
    simp only [h0, total_ind]
    simp only [ind, if_true, Finset.sum_const, Finset.card_univ, card_perm hR, nsmul_eq_mul,
      mul_one, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    field_simp
  | succ m ih =>
    intro hmn X hX
    have hm : m < n := by omega
    rw [prob_sum_ind π v _ (fun e σ b => prefixSet σ m = X.erase e ∧ σ ⟨m, hm⟩ = e ∧ True) X
      (fun σ b => by
        by_cases h : prefixSet σ (m + 1) = X
        · have hmem : σ ⟨m, hm⟩ ∈ X := by rw [← h, prefix_succ σ m hm]; simp
          rw [Finset.sum_eq_single_of_mem _ hmem (fun e' _ hne => by
            simp [ind, Ne.symm hne])]
          have : prefixSet σ m = X.erase (σ ⟨m, hm⟩) := by
            rw [← h, prefix_succ σ m hm, Finset.erase_insert (not_mem_prefix σ m hm)]
          simp [ind, h, this]
        · rw [Finset.sum_eq_zero (fun e he => ?_)]
          · simp [ind, h]
          · simp only [ind, and_true]
            rw [if_neg]
            rintro ⟨h1, h2⟩
            apply h
            rw [prefix_succ σ m hm, h1, h2, Finset.insert_erase he])]
    have hterm : ∀ e ∈ X, prob π v (fun σ b => prefixSet σ m = X.erase e ∧ σ ⟨m, hm⟩ = e ∧ True)
        = 1 / ((n : ℝ) - m) * (((m.factorial : ℝ) * ((n - m).factorial : ℝ)) / (n.factorial : ℝ)) := by
      intro e he
      rw [uniform_next hR π v m hm (X.erase e) (by rw [Finset.card_erase_of_mem he, hX]; rfl) e
        (Finset.notMem_erase e X) (fun _ _ => True) (fun _ _ _ _ _ => Iff.rfl)]
      rw [← ih hm.le (X.erase e) (by rw [Finset.card_erase_of_mem he, hX]; rfl)]
      congr 2
      funext σ b
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hX, nsmul_eq_mul]
    obtain ⟨k, hk⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
    have hk' : n - (m + 1) = k := by omega
    rw [hk, hk', Nat.factorial_succ, Nat.factorial_succ m]
    have hnm : (n : ℝ) - m = (k : ℝ) + 1 := by
      have : (n : ℝ) = m + (k + 1) := by exact_mod_cast (show n = m + (k + 1) by omega)
      linarith
    rw [hnm]
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    push_cast
    field_simp

end PRB

open PRB in
theorem solution {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (hR : Fintype.card R = n) (π : Policy n d F) (v : R → Fin d → F) :
    (∀ σ : Fin n ≃ R, ∑ b : Fin n → Bool, runProb π v σ b = 1) ∧
    (∀ (t : Fin n) (e : R), prob π v (fun σ _ => σ t = e) = 1 / (n : ℝ)) ∧
    (∀ m : ℕ, m ≤ n → ∀ Y : Finset R, Y.card = m →
      prob π v (fun σ _ => prefixSet σ m = Y) =
        ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) / (n.factorial : ℝ)) ∧
    (∀ (t : Fin n) (A : (Fin n ≃ R) → (Fin n → Bool) → Prop),
      (∀ σ b b', (∀ s : Fin n, s < t → b s = b' s) → (A σ b ↔ A σ b')) →
      ∀ c : ℝ, (∀ σ b, A σ b → acceptProb π v σ b t = c) →
      prob π v (fun σ b => A σ b ∧ b t = true) = c * prob π v A ∧
      prob π v (fun σ b => A σ b ∧ b t = false) = (1 - c) * prob π v A) ∧
    (∀ (m : ℕ) (hm : m < n) (Y : Finset R), Y.card = m → ∀ e ∉ Y,
      ∀ B : (Fin n ≃ R) → (Fin n → Bool) → Prop,
      (∀ σ σ' b b', (∀ t : Fin n, (t : ℕ) < m → σ t = σ' t ∧ b t = b' t) →
        (B σ b ↔ B σ' b')) →
      prob π v (fun σ b => prefixSet σ m = Y ∧ σ ⟨m, hm⟩ = e ∧ B σ b) =
        1 / ((n : ℝ) - m) * prob π v (fun σ b => prefixSet σ m = Y ∧ B σ b)) := by
  refine ⟨total π v, sigma_pos hR π v, prefix_count hR π v, ?_, ?_⟩
  · intro t A hA c hc
    have h1 := fresh π v t A hA c hc true
    have h2 := fresh π v t A hA c hc false
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    exact ⟨h1, h2⟩
  · intro m hm Y hY e he B hB
    exact uniform_next hR π v m hm Y hY e he B hB
