-- Prove2me | solution 1 for InfoCausalityGW.lemma_C1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:10:01.685204+00:00
-- url     : https://prove2.me/submissions/8c673cd1-ab63-4c16-893c-d6f7a5362daf

import Mathlib
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open InfoCausalityGW
open scoped BigOperators
open Classical

namespace T2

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

section Gap

variable {M B : Type} [Fintype M] [Fintype B]

/-- The Jensen gap `Γ(Σ_m v_m) − Σ_m Γ(v_m)`. -/
noncomputable def gap (v : M → B → ℝ) : ℝ := Gam (fun b => ∑ m, v m b) - ∑ m, Gam (v m)

lemma gap_nonneg (v : M → B → ℝ) (hv : ∀ m b, 0 ≤ v m b) : 0 ≤ gap v := by
  unfold gap
  have := Gam_sum Finset.univ v hv
  linarith

end Gap

section Ent2

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- `cmi` as a difference of conditional entropies, in Γ form. -/
lemma cmi_gap (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi p X Y Z = ∑ z, gap (fun y x => law p (fun ω => (X ω, (Y ω, Z ω))) (x, (y, z))) := by
  have h1 : cmi p X Y Z = condEnt p X Z - condEnt p X (fun ω => (Y ω, Z ω)) := by
    unfold cmi condEnt
    ring
  rw [h1, condEnt_gam p hp, condEnt_gam p hp, Fintype.sum_prod_type_right]
  unfold gap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  congr 2
  funext x
  have := law_comp p (fun ω => (X ω, (Y ω, Z ω))) (fun w => (w.1, w.2.2)) (x, z)
  simp only at this
  rw [this, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type_right, Finset.sum_eq_single z]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      simp
    · intro z' _ hz
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      intro h
      exact hz (Prod.mk.inj h).2
    · simp
  · intro x' _ hx
    apply Finset.sum_eq_zero
    intro w _
    rw [if_neg]
    intro h
    exact hx (Prod.mk.inj h).1
  · simp

lemma ent_unit (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) : ent p (fun _ => ()) = 0 := by
  unfold ent FuchsVdGraaf.entropy law
  simp [hp1]

lemma subadd (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (X : Ω → α) (Y : Ω → β) :
    ent p (fun ω => (X ω, Y ω)) ≤ ent p X + ent p Y := by
  have h := condEnt_coarsen p hp X Y (fun _ => ())
  unfold condEnt at h
  have e1 : ent p (fun ω => (X ω, ())) = ent p X := by
    apply ent_equiv
    intro ω ω'
    simp
  rw [e1, ent_unit p hp1] at h
  linarith

lemma ent_prod (f : α → ℝ) (g : β → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    (hf1 : ∑ a, f a = 1) (hg1 : ∑ b, g b = 1) :
    FuchsVdGraaf.entropy (fun t : α × β => f t.1 * g t.2) =
      FuchsVdGraaf.entropy f + FuchsVdGraaf.entropy g := by
  unfold FuchsVdGraaf.entropy
  rw [Fintype.sum_prod_type]
  have : ∀ a b, f a * g b * Real.logb 2 (f a * g b) =
      g b * (f a * Real.logb 2 (f a)) + f a * (g b * Real.logb 2 (g b)) := by
    intro a b
    rcases (hf a).eq_or_lt with ha | ha
    · rw [← ha]; simp
    · rcases (hg b).eq_or_lt with hb | hb
      · rw [← hb]; simp
      · rw [Real.logb_mul ha.ne' hb.ne']
        ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hg1, hf1]
  simp only [one_mul, mul_one]
  ring

end Ent2

section Contr

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]

lemma sumB_eq_margA [Nonempty IB] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (a : OA) (x : IA)
    (y : IB) : ∑ b, P a b x y = margA P a x := by
  unfold margA
  have : ∀ y', ∑ b, P a b x y' = ∑ b, P a b x y := fun y' => hP.2.2.2 a x y' y
  rw [Finset.sum_congr rfl (fun y' _ => this y'), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card IB : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := IB)
    exact_mod_cast this.ne'
  field_simp

lemma margA_rows [Nonempty IB] (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (x : IA) :
    ∑ a, margA P a x = 1 := by
  set y := Classical.arbitrary IB
  rw [← hP.2.1 x y]
  exact Finset.sum_congr rfl (fun a _ => (sumB_eq_margA P hP a x y).symm)

end Contr

section Extra

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma cmi_eq (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    cmi p X Y Z = condEnt p X Z - condEnt p X (fun ω => (Y ω, Z ω)) := by
  unfold cmi condEnt
  ring

lemma mi_swap (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : mi p X Y = ent p Y - condEnt p Y X := by
  unfold mi condEnt
  rw [ent_equiv p (fun ω => (X ω, Y ω)) (fun ω => (Y ω, X ω)) (by
    intro ω ω'; simp only [Prod.mk.injEq]; tauto)]
  ring


end Extra

end T2

namespace AD

variable {c : ℕ} {I O : Type}

lemma hist_succ (σ : Strategy c I O) (b : Fin c → O) (t : ℕ) :
    Strategy.hist σ b (t + 1) = Strategy.hist σ b t ++ [b (σ (Strategy.hist σ b t)).1] := rfl

lemma hist_length (σ : Strategy c I O) (b : Fin c → O) (t : ℕ) : (Strategy.hist σ b t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [hist_succ, List.length_append, ih]; rfl

lemma hist_take (σ : Strategy c I O) (b : Fin c → O) (t t' : ℕ) (h : t' ≤ t) :
    (Strategy.hist σ b t).take t' = Strategy.hist σ b t' := by
  induction t with
  | zero =>
    have : t' = 0 := by omega
    subst this; rfl
  | succ t ih =>
    rcases Nat.lt_or_ge t' (t + 1) with h1 | h1
    · rw [hist_succ, List.take_append_of_le_length (by rw [hist_length]; omega), ih (by omega)]
    · have : t' = t + 1 := by omega
      subst this
      rw [List.take_of_length_le (by rw [hist_length])]

lemma hist_prefix (σ : Strategy c I O) (b b' : Fin c → O) (t : ℕ)
    (h : Strategy.hist σ b t = Strategy.hist σ b' t) (t' : ℕ) (ht : t' ≤ t) :
    Strategy.hist σ b t' = Strategy.hist σ b' t' := by
  rw [← hist_take σ b t t' ht, ← hist_take σ b' t t' ht, h]

lemma hist_val (σ : Strategy c I O) (b b' : Fin c → O) (t : ℕ)
    (h : Strategy.hist σ b t = Strategy.hist σ b' t) (t' : ℕ) (ht : t' < t) :
    b (σ (Strategy.hist σ b t')).1 = b' (σ (Strategy.hist σ b' t')).1 := by
  have h1 := hist_prefix σ b b' t h (t' + 1) ht
  rw [hist_succ, hist_succ] at h1
  have h2 := hist_prefix σ b b' t h t' (by omega)
  rw [h2] at h1
  have := List.append_cancel_left h1
  rw [h2]
  simpa using this

lemma hist_update (σ : Strategy c I O) (b : Fin c → O) (j : Fin c) (o : O) (t : ℕ)
    (hj : ∀ t' < t, (σ (Strategy.hist σ b t')).1 ≠ j) :
    Strategy.hist σ (Function.update b j o) t = Strategy.hist σ b t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hist_succ, hist_succ, ih (fun t' ht' => hj t' (by omega))]
    congr 2
    rw [Function.update_of_ne (hj t (by omega))]

lemma inputOf_step [Nonempty I] (σ : Strategy c I O) (hσ : Strategy.IsValid σ) (b : Fin c → O) (t : Fin c) :
    Strategy.inputOf σ b (Strategy.step σ b t).1 = (Strategy.step σ b t).2 := by
  unfold Strategy.inputOf
  have h : ∃ i : Fin c, (Strategy.step σ b i).1 = (Strategy.step σ b t).1 := ⟨t, rfl⟩
  rw [dif_pos h]
  have := h.choose_spec
  have := hσ b this
  rw [this]

lemma val_ne (σ : Strategy c I O) (hσ : Strategy.IsValid σ) (b : Fin c → O) (t t' : ℕ) (ht : t < c)
    (ht' : t' < t) : (σ (Strategy.hist σ b t')).1 ≠ (σ (Strategy.hist σ b t)).1 := by
  intro h
  have := hσ b (a₁ := ⟨t', by omega⟩) (a₂ := ⟨t, ht⟩) h
  simp only [Fin.mk.injEq] at this
  omega

lemma surj_step (σ : Strategy c I O) (hσ : Strategy.IsValid σ) (b : Fin c → O) (j : Fin c) :
    ∃ t : Fin c, (σ (Strategy.hist σ b t)).1 = j := by
  have hinj := hσ b
  have hsurj : Function.Surjective (fun i : Fin c => (Strategy.step σ b i).1) :=
    Finite.surjective_of_injective hinj
  obtain ⟨t, ht⟩ := hsurj j
  exact ⟨t, ht⟩

theorem core [Fintype O] [DecidableEq O] (σ : Strategy c I O) (hσ : Strategy.IsValid σ) (κ : Fin c → I → O → ℝ)
    (hκ : ∀ j y, ∑ o, κ j y o = 1) :
    ∀ m t0 (b₀ : Fin c → O), t0 + m = c →
      ∑ b ∈ Finset.univ.filter (fun b => Strategy.hist σ b t0 = Strategy.hist σ b₀ t0),
        ∏ t ∈ Finset.Ico t0 c, κ (σ (Strategy.hist σ b t)).1 (σ (Strategy.hist σ b t)).2
          (b (σ (Strategy.hist σ b t)).1) = 1 := by
  intro m
  induction m with
  | zero =>
    intro t0 b₀ hm
    have ht0 : t0 = c := by omega
    subst ht0
    simp only [Finset.Ico_self, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : Finset.univ.filter (fun b => Strategy.hist σ b t0 = Strategy.hist σ b₀ t0) = {b₀} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        funext j
        obtain ⟨t, ht⟩ := surj_step σ hσ b₀ j
        have h1 := hist_prefix σ b b₀ t0 h t (le_of_lt t.isLt)
        have h2 := hist_val σ b b₀ t0 h t t.isLt
        rw [h1] at h2
        rw [← ht]
        exact h2
      · intro h; rw [h]
    rw [this]
    simp
  | succ m ih =>
    intro t0 b₀ hm
    have ht0 : t0 < c := by omega
    set h := Strategy.hist σ b₀ t0 with hh
    set j0 := (σ h).1 with hj0
    set y0 := (σ h).2 with hy0
    have hsplit : ∀ b ∈ Finset.univ.filter (fun b => Strategy.hist σ b t0 = h),
        ∏ t ∈ Finset.Ico t0 c, κ (σ (Strategy.hist σ b t)).1 (σ (Strategy.hist σ b t)).2
          (b (σ (Strategy.hist σ b t)).1) =
        κ j0 y0 (b j0) * ∏ t ∈ Finset.Ico (t0 + 1) c, κ (σ (Strategy.hist σ b t)).1
          (σ (Strategy.hist σ b t)).2 (b (σ (Strategy.hist σ b t)).1) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      rw [Finset.prod_eq_prod_Ico_succ_bot ht0, hb.2]
    rw [Finset.sum_congr rfl hsplit]
    rw [← Finset.sum_fiberwise (Finset.univ.filter (fun b => Strategy.hist σ b t0 = h)) (fun b => b j0)]
    have hpast : ∀ t' < t0, (σ (Strategy.hist σ b₀ t')).1 ≠ j0 := fun t' ht' => val_ne σ hσ b₀ t0 t' ht0 ht'
    have hfib : ∀ o : O, (Finset.univ.filter (fun b => Strategy.hist σ b t0 = h)).filter (fun b => b j0 = o) =
        Finset.univ.filter (fun b => Strategy.hist σ b (t0 + 1) =
          Strategy.hist σ (Function.update b₀ j0 o) (t0 + 1)) := by
      intro o
      have hbo : Strategy.hist σ (Function.update b₀ j0 o) (t0 + 1) = h ++ [o] := by
        rw [hist_succ, hist_update σ b₀ j0 o t0 hpast]
        rw [← hh, Function.update_self]
      rw [hbo]
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        rw [hist_succ, h1, h2]
      · intro h1
        have h2 : Strategy.hist σ b t0 = h := by
          rw [← hist_take σ b (t0 + 1) t0 (by omega), h1]
          rw [List.take_append_of_le_length (by rw [hh, hist_length])]
          rw [List.take_of_length_le (by rw [hh, hist_length])]
        refine ⟨h2, ?_⟩
        rw [hist_succ, h2] at h1
        have := List.append_cancel_left h1
        simpa using this
    have : ∀ o : O, ∑ b ∈ (Finset.univ.filter (fun b => Strategy.hist σ b t0 = h)).filter (fun b => b j0 = o),
        κ j0 y0 (b j0) * ∏ t ∈ Finset.Ico (t0 + 1) c, κ (σ (Strategy.hist σ b t)).1
          (σ (Strategy.hist σ b t)).2 (b (σ (Strategy.hist σ b t)).1) = κ j0 y0 o := by
      intro o
      rw [Finset.sum_congr rfl (fun b hb => by rw [(Finset.mem_filter.mp hb).2])]
      rw [← Finset.mul_sum, hfib o, ih (t0 + 1) (Function.update b₀ j0 o) (by omega), mul_one]
    rw [Finset.sum_congr rfl (fun o _ => this o)]
    exact hκ j0 y0

theorem adapt_one [Fintype O] [DecidableEq O] [Nonempty I] (σ : Strategy c I O) (hσ : Strategy.IsValid σ)
    (κ : Fin c → I → O → ℝ) (hκ : ∀ j y, ∑ o, κ j y o = 1) :
    ∑ b : Fin c → O, ∏ j, κ j (Strategy.inputOf σ b j) (b j) = 1 := by
  have hre : ∀ b : Fin c → O, ∏ j, κ j (Strategy.inputOf σ b j) (b j) =
      ∏ t ∈ Finset.Ico 0 c, κ (σ (Strategy.hist σ b t)).1 (σ (Strategy.hist σ b t)).2
        (b (σ (Strategy.hist σ b t)).1) := by
    intro b
    have hbij : Function.Bijective (fun t : Fin c => (Strategy.step σ b t).1) := by
      have := hσ b
      exact ⟨this, Finite.surjective_of_injective this⟩
    rw [← Equiv.prod_comp (Equiv.ofBijective _ hbij)]
    simp only [Equiv.ofBijective_apply]
    rw [← Finset.range_eq_Ico, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl (fun t _ => ?_)
    rw [inputOf_step σ hσ b t]
    rfl
  rw [Finset.sum_congr rfl (fun b _ => hre b)]
  obtain ⟨b₀⟩ : Nonempty (Fin c → O) := by
    by_cases hc : c = 0
    · subst hc; exact ⟨fun i => i.elim0⟩
    · have : Nonempty O := by
        by_contra hO
        rw [not_nonempty_iff] at hO
        have h0 : ∀ j y, ∑ o : O, κ j y o = 0 := fun j y => Finset.sum_of_isEmpty _
        have := hκ ⟨0, Nat.pos_of_ne_zero hc⟩ (Classical.arbitrary I)
        rw [h0] at this
        exact zero_ne_one this
      exact ⟨fun _ => Classical.arbitrary O⟩
  have := core σ hσ κ hκ c 0 b₀ (by omega)
  have hf : Finset.univ.filter (fun b => Strategy.hist σ b 0 = Strategy.hist σ b₀ 0) = Finset.univ := by
    ext b; simp [Strategy.hist]
  rw [hf] at this
  exact this

theorem adapt_sum [Fintype O] [DecidableEq O] [Nonempty I] (σ : Strategy c I O) (hσ : Strategy.IsValid σ)
    (κ : Fin c → I → O → ℝ) (hκ0 : ∀ j y o, 0 ≤ κ j y o) (μ : Fin c → ℝ) (hκ : ∀ j y, ∑ o, κ j y o = μ j) :
    ∑ b : Fin c → O, ∏ j, κ j (Strategy.inputOf σ b j) (b j) = ∏ j, μ j := by
  by_cases hμ : ∃ j, μ j = 0
  · obtain ⟨j0, hj0⟩ := hμ
    have hz : ∀ y o, κ j0 y o = 0 := by
      intro y o
      have h1 := hκ j0 y
      rw [hj0] at h1
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun o _ => hκ0 j0 y o)).mp h1 o (Finset.mem_univ o)
    rw [Finset.prod_eq_zero (Finset.mem_univ j0) hj0]
    apply Finset.sum_eq_zero
    intro b _
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (hz _ _)
  · simp only [not_exists] at hμ
    set κh : Fin c → I → O → ℝ := fun j y o => κ j y o / μ j with hκh
    have hκh1 : ∀ j y, ∑ o, κh j y o = 1 := by
      intro j y
      rw [hκh]
      simp only
      rw [← Finset.sum_div, hκ j y, div_self (hμ j)]
    have hfac : ∀ b : Fin c → O, ∏ j, κ j (Strategy.inputOf σ b j) (b j) =
        (∏ j, μ j) * ∏ j, κh j (Strategy.inputOf σ b j) (b j) := by
      intro b
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [hκh]
      simp only
      field_simp [hμ j]
    rw [Finset.sum_congr rfl (fun b _ => hfac b), ← Finset.mul_sum, adapt_one σ hσ κh hκh1, mul_one]

end AD

namespace C1

open T2 AD

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k c d' : ℕ}

lemma margA_nonneg (P : Behavior IA IB OA OB) (hP : IsNonSignaling P) (a : OA) (x : IA) :
    0 ≤ margA P a x := by
  unfold margA
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun b _ => hP.1 _ _ _ _)))

lemma lawR_det (boxes : Fin c → Behavior IA IB OA OB) (hNS : ∀ j, IsNonSignaling (boxes j))
    (pR : (Fin n → Fin k) → ℝ) (π : DetProtocol n k c d' IA IB OA OB) (hπ : π.IsValid) (s : Fin n) :
    law (detLaw boxes pR π s) (fun ω => ω.1) = pR := by
  classical
  obtain ⟨hA, hB, hch0, hch1⟩ := hπ
  funext r
  unfold law detLaw
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r]
  · simp only [if_true]
    -- inner sum over (a, b, m')
    have hinner : ∀ a : Fin c → OA, ∑ x : (Fin c → OB) × Fin d',
        pR r * π.chan r a x.2 * ∏ j, boxes j (a j) (x.1 j) (Strategy.inputOf (π.alice r) a j)
          (Strategy.inputOf (π.bob s x.2) x.1 j) =
        pR r * ∏ j, margA (boxes j) (a j) (Strategy.inputOf (π.alice r) a j) := by
      intro a
      rw [Fintype.sum_prod_type_right]
      have hb : ∀ m' : Fin d', ∑ b : Fin c → OB, pR r * π.chan r a m' *
          ∏ j, boxes j (a j) (b j) (Strategy.inputOf (π.alice r) a j) (Strategy.inputOf (π.bob s m') b j) =
          pR r * π.chan r a m' * ∏ j, margA (boxes j) (a j) (Strategy.inputOf (π.alice r) a j) := by
        intro m'
        rw [← Finset.mul_sum]
        congr 1
        exact adapt_sum (π.bob s m') (hB s m')
          (fun j y o => boxes j (a j) o (Strategy.inputOf (π.alice r) a j) y)
          (fun j y o => (hNS j).1 _ _ _ _)
          (fun j => margA (boxes j) (a j) (Strategy.inputOf (π.alice r) a j))
          (fun j y => sumB_eq_margA (boxes j) (hNS j) _ _ y)
      simp only [hb]
      rw [← Finset.sum_mul, ← Finset.mul_sum, hch1 r a, mul_one]
    rw [Fintype.sum_prod_type]
    simp only [hinner]
    rw [← Finset.mul_sum]
    rw [adapt_sum (π.alice r) (hA r) (fun j x o => margA (boxes j) o x)
      (fun j x o => margA_nonneg (boxes j) (hNS j) o x) (fun _ => 1)
      (fun j x => margA_rows (boxes j) (hNS j) x)]
    simp
  · intro r' _ hr
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg hr]
  · simp

section Convex

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma law_mix (lam : ℝ) (p1 p0 : Ω → ℝ) {δ : Type} [Fintype δ] [DecidableEq δ] (W : Ω → δ) (w : δ) :
    law (fun ω => lam * p1 ω + (1 - lam) * p0 ω) W w = lam * law p1 W w + (1 - lam) * law p0 W w := by
  unfold law
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  split_ifs <;> ring

lemma condEnt_mix_ge (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (p1 p0 : Ω → ℝ) (hp1 : ∀ ω, 0 ≤ p1 ω)
    (hp0 : ∀ ω, 0 ≤ p0 ω) (X : Ω → α) (Y : Ω → β) :
    lam * condEnt p1 X Y + (1 - lam) * condEnt p0 X Y ≤
      condEnt (fun ω => lam * p1 ω + (1 - lam) * p0 ω) X Y := by
  have hmix0 : ∀ ω, 0 ≤ lam * p1 ω + (1 - lam) * p0 ω := fun ω =>
    add_nonneg (mul_nonneg h0 (hp1 ω)) (mul_nonneg (by linarith) (hp0 ω))
  rw [condEnt_gam _ hp1, condEnt_gam _ hp0, condEnt_gam _ hmix0, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  simp only [law_mix]
  rw [← Gam_smul _ lam h0, ← Gam_smul _ (1 - lam) (by linarith)]
  exact Gam_add _ _ (fun x => mul_nonneg h0 (law_nonneg _ hp1 _ _))
    (fun x => mul_nonneg (by linarith) (law_nonneg _ hp0 _ _))

lemma condEnt_mix_eq (lam : ℝ) (p1 p0 : Ω → ℝ) (hp1 : ∀ ω, 0 ≤ p1 ω) (hp0 : ∀ ω, 0 ≤ p0 ω)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (X : Ω → α) (Y : Ω → β)
    (hlaw : law p1 (fun ω => (X ω, Y ω)) = law p0 (fun ω => (X ω, Y ω))) :
    condEnt (fun ω => lam * p1 ω + (1 - lam) * p0 ω) X Y =
      lam * condEnt p1 X Y + (1 - lam) * condEnt p0 X Y := by
  have hmix0 : ∀ ω, 0 ≤ lam * p1 ω + (1 - lam) * p0 ω := fun ω =>
    add_nonneg (mul_nonneg h0 (hp1 ω)) (mul_nonneg (by linarith) (hp0 ω))
  have hl : law (fun ω => lam * p1 ω + (1 - lam) * p0 ω) (fun ω => (X ω, Y ω)) =
      law p1 (fun ω => (X ω, Y ω)) := by
    funext w
    rw [law_mix, hlaw]
    ring
  rw [condEnt_congr _ p1 hmix0 hp1 X Y X Y hl, condEnt_congr p0 p1 hp0 hp1 X Y X Y hlaw.symm]
  ring

lemma cmi_convex (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (p1 p0 : Ω → ℝ) (hp1 : ∀ ω, 0 ≤ p1 ω)
    (hp0 : ∀ ω, 0 ≤ p0 ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (hlaw : law p1 (fun ω => (X ω, Z ω)) = law p0 (fun ω => (X ω, Z ω))) :
    cmi (fun ω => lam * p1 ω + (1 - lam) * p0 ω) X Y Z ≤
      lam * cmi p1 X Y Z + (1 - lam) * cmi p0 X Y Z := by
  rw [cmi_eq, cmi_eq, cmi_eq, condEnt_mix_eq lam p1 p0 hp1 hp0 h0 h1 X Z hlaw]
  have := condEnt_mix_ge lam h0 h1 p1 p0 hp1 hp0 X (fun ω => (Y ω, Z ω))
  linarith

/-- Concavity of `I(W : M)` in the law when the conditional law of `M` given `W` is fixed. -/
lemma mi_concave (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (q1 q0 : Ω → ℝ) (hq1 : ∀ ω, 0 ≤ q1 ω)
    (hq0 : ∀ ω, 0 ≤ q0 ω) (hq1s : ∑ ω, q1 ω = 1) (hq0s : ∑ ω, q0 ω = 1) (W : Ω → α) (M : Ω → β)
    (c1 c0 : α → ℝ) (hc1 : ∀ w, 0 ≤ c1 w) (hc0 : ∀ w, 0 ≤ c0 w) (K : β → α → ℝ)
    (hL1 : ∀ m w, law q1 (fun ω => (M ω, W ω)) (m, w) = c1 w * K m w)
    (hL0 : ∀ m w, law q0 (fun ω => (M ω, W ω)) (m, w) = c0 w * K m w) :
    lam * mi q1 W M + (1 - lam) * mi q0 W M ≤ mi (fun ω => lam * q1 ω + (1 - lam) * q0 ω) W M := by
  have hmix0 : ∀ ω, 0 ≤ lam * q1 ω + (1 - lam) * q0 ω := fun ω =>
    add_nonneg (mul_nonneg h0 (hq1 ω)) (mul_nonneg (by linarith) (hq0 ω))
  rw [mi_swap, mi_swap, mi_swap]
  -- conditional entropy is linear
  have hce : condEnt (fun ω => lam * q1 ω + (1 - lam) * q0 ω) M W =
      lam * condEnt q1 M W + (1 - lam) * condEnt q0 M W := by
    rw [condEnt_gam _ hq1, condEnt_gam _ hq0, condEnt_gam _ hmix0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    simp only [law_mix, hL1, hL0]
    have hK0 : ∀ m, 0 ≤ K m w ∨ (c1 w = 0 ∧ c0 w = 0) := by
      intro m
      by_cases hc : c1 w = 0 ∧ c0 w = 0
      · exact Or.inr hc
      · left
        rcases not_and_or.mp hc with hc' | hc'
        · have := law_nonneg q1 hq1 (fun ω => (M ω, W ω)) (m, w)
          rw [hL1] at this
          exact nonneg_of_mul_nonneg_right (by linarith) (lt_of_le_of_ne (hc1 w) (Ne.symm hc'))
        · have := law_nonneg q0 hq0 (fun ω => (M ω, W ω)) (m, w)
          rw [hL0] at this
          exact nonneg_of_mul_nonneg_right (by linarith) (lt_of_le_of_ne (hc0 w) (Ne.symm hc'))
    by_cases hc : c1 w = 0 ∧ c0 w = 0
    · simp [hc.1, hc.2, Gam]
    · have hK : ∀ m, 0 ≤ K m w := fun m => (hK0 m).resolve_right hc
      have e1 : (fun m => lam * (c1 w * K m w) + (1 - lam) * (c0 w * K m w)) =
          fun m => (lam * c1 w + (1 - lam) * c0 w) * K m w := by funext m; ring
      rw [e1, Gam_smul _ _ (add_nonneg (mul_nonneg h0 (hc1 w)) (mul_nonneg (by linarith) (hc0 w))),
        Gam_smul _ _ (hc1 w), Gam_smul _ _ (hc0 w)]
      ring
  -- entropy is concave
  have hent : lam * ent q1 M + (1 - lam) * ent q0 M ≤ ent (fun ω => lam * q1 ω + (1 - lam) * q0 ω) M := by
    have hs : ∀ (q : Ω → ℝ), (∀ ω, 0 ≤ q ω) → ∑ ω, q ω = 1 → ent q M = Gam (law q M) := by
      intro q hq hqs
      have htot : ∑ m, law q M m = 1 := by
        unfold law
        rw [Finset.sum_comm, ← hqs]
        refine Finset.sum_congr rfl (fun ω _ => ?_)
        rw [Finset.sum_ite_eq]
        simp
      rw [Gam_eq_ent _ (fun m => law_nonneg q hq M m), htot, one_mul]
      unfold ent
      congr 1
      funext m
      rw [div_one]
    have hmixs : ∑ ω, (lam * q1 ω + (1 - lam) * q0 ω) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1s, hq0s]; ring
    rw [hs q1 hq1 hq1s, hs q0 hq0 hq0s, hs _ hmix0 hmixs]
    have e : law (fun ω => lam * q1 ω + (1 - lam) * q0 ω) M =
        fun m => lam * law q1 M m + (1 - lam) * law q0 M m := by
      funext m; exact law_mix lam q1 q0 M m
    rw [e, ← Gam_smul _ lam h0, ← Gam_smul _ (1 - lam) (by linarith)]
    exact Gam_add _ _ (fun m => mul_nonneg h0 (law_nonneg _ hq1 _ _))
      (fun m => mul_nonneg (by linarith) (law_nonneg _ hq0 _ _))
  rw [hce]
  linarith

end Convex

section Main

variable {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
  [Nonempty IA] [Nonempty IB]

variable {n k c d' : ℕ}

lemma mix_apply (lam : ℝ) (P' P'' : Behavior IA IB OA OB) (a b x y) :
    (lam • P' + (1 - lam) • P'') a b x y = lam * P' a b x y + (1 - lam) * P'' a b x y := by
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma margA_mix (lam : ℝ) (P' P'' : Behavior IA IB OA OB) (a x) :
    margA (lam • P' + (1 - lam) • P'') a x = lam * margA P' a x + (1 - lam) * margA P'' a x := by
  unfold margA
  simp only [mix_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma prod_update (boxes : Fin c → Behavior IA IB OA OB) (i : Fin c) (F : Behavior IA IB OA OB → Fin c → ℝ)
    (Q : Behavior IA IB OA OB) :
    ∏ j, F (Function.update boxes i Q j) j = F Q i * ∏ j ∈ ({i}ᶜ : Finset (Fin c)), F (boxes j) j := by
  rw [Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hji : j ≠ i := by simpa using hj
  rw [Function.update_of_ne hji]

lemma detLaw_mix (boxes : Fin c → Behavior IA IB OA OB) (i : Fin c) (P' P'' : Behavior IA IB OA OB)
    (lam : ℝ) (pR : (Fin n → Fin k) → ℝ) (π : DetProtocol n k c d' IA IB OA OB) (s : Fin n) (ω) :
    detLaw (Function.update boxes i (lam • P' + (1 - lam) • P'')) pR π s ω =
      lam * detLaw (Function.update boxes i P') pR π s ω +
        (1 - lam) * detLaw (Function.update boxes i P'') pR π s ω := by
  unfold detLaw
  have key := fun Q => prod_update boxes i
    (fun B j => B (ω.2.1 j) (ω.2.2.1 j) (Strategy.inputOf (π.alice ω.1) ω.2.1 j)
      (Strategy.inputOf (π.bob s ω.2.2.2) ω.2.2.1 j)) Q
  rw [key, key, key, mix_apply]
  ring

lemma detAliceLaw_mix (boxes : Fin c → Behavior IA IB OA OB) (i : Fin c) (P' P'' : Behavior IA IB OA OB)
    (lam : ℝ) (pR : (Fin n → Fin k) → ℝ) (π : DetProtocol n k c d' IA IB OA OB) (ω) :
    detAliceLaw (Function.update boxes i (lam • P' + (1 - lam) • P'')) pR π ω =
      lam * detAliceLaw (Function.update boxes i P') pR π ω +
        (1 - lam) * detAliceLaw (Function.update boxes i P'') pR π ω := by
  unfold detAliceLaw
  have key := fun Q => prod_update boxes i
    (fun B j => margA B (ω.2.1 j) (Strategy.inputOf (π.alice ω.1) ω.2.1 j)) Q
  rw [key, key, key, margA_mix]
  ring

lemma detLaw_nonneg (boxes : Fin c → Behavior IA IB OA OB) (hNS : ∀ j, IsNonSignaling (boxes j))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR) (π : DetProtocol n k c d' IA IB OA OB) (hπ : π.IsValid)
    (s : Fin n) (ω) : 0 ≤ detLaw boxes pR π s ω := by
  unfold detLaw
  exact mul_nonneg (mul_nonneg (hpR.1 _) (hπ.2.2.1 _ _ _)) (Finset.prod_nonneg (fun j _ => (hNS j).1 _ _ _ _))

lemma detAlice_nonneg (boxes : Fin c → Behavior IA IB OA OB) (hNS : ∀ j, IsNonSignaling (boxes j))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR) (π : DetProtocol n k c d' IA IB OA OB) (hπ : π.IsValid)
    (ω) : 0 ≤ detAliceLaw boxes pR π ω := by
  unfold detAliceLaw
  exact mul_nonneg (mul_nonneg (hpR.1 _) (hπ.2.2.1 _ _ _))
    (Finset.prod_nonneg (fun j _ => margA_nonneg (boxes j) (hNS j) _ _))

lemma detAlice_total (boxes : Fin c → Behavior IA IB OA OB) (hNS : ∀ j, IsNonSignaling (boxes j))
    (pR : (Fin n → Fin k) → ℝ) (hpR : IsProbVec pR) (π : DetProtocol n k c d' IA IB OA OB) (hπ : π.IsValid) :
    ∑ ω, detAliceLaw boxes pR π ω = 1 := by
  classical
  unfold detAliceLaw
  rw [← hpR.2, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Fintype.sum_prod_type]
  have : ∀ a : Fin c → OA, ∑ m', pR r * π.chan r a m' *
      ∏ j, margA (boxes j) (a j) (Strategy.inputOf (π.alice r) a j) =
      pR r * ∏ j, margA (boxes j) (a j) (Strategy.inputOf (π.alice r) a j) := by
    intro a
    rw [← Finset.sum_mul, ← Finset.mul_sum, hπ.2.2.2 r a, mul_one]
  simp only [this]
  rw [← Finset.mul_sum, adapt_sum (π.alice r) (hπ.1 r) (fun j x o => margA (boxes j) o x)
    (fun j x o => margA_nonneg (boxes j) (hNS j) o x) (fun _ => 1)
    (fun j x => margA_rows (boxes j) (hNS j) x)]
  simp

lemma lawRpre (boxes : Fin c → Behavior IA IB OA OB) (hNS : ∀ j, IsNonSignaling (boxes j))
    (pR : (Fin n → Fin k) → ℝ) (π : DetProtocol n k c d' IA IB OA OB) (hπ : π.IsValid) (s : Fin n) :
    law (detLaw boxes pR π s) (fun ω => (ω.1 s, prefixOf ω.1 s)) =
      fun z => ∑ r, if (r s, prefixOf r s) = z then pR r else 0 := by
  funext z
  have := law_comp (detLaw boxes pR π s) (fun ω => ω.1) (fun r => (r s, prefixOf r s)) z
  rw [this, lawR_det boxes hNS pR π hπ s]

lemma lawMW (boxes : Fin c → Behavior IA IB OA OB) (pR : (Fin n → Fin k) → ℝ)
    (π : DetProtocol n k c d' IA IB OA OB) (m' : Fin d') (w : (Fin n → Fin k) × (Fin c → OA)) :
    law (detAliceLaw boxes pR π) (fun ω => (ω.2.2, (ω.1, ω.2.1))) (m', w) =
      (pR w.1 * ∏ j, margA (boxes j) (w.2 j) (Strategy.inputOf (π.alice w.1) w.2 j)) * π.chan w.1 w.2 m' := by
  classical
  obtain ⟨r0, a0⟩ := w
  unfold law
  rw [Finset.sum_eq_single (r0, a0, m')]
  · simp only [if_true]
    unfold detAliceLaw
    ring
  · intro ω _ hω
    rw [if_neg]
    intro h
    apply hω
    obtain ⟨r, a, m⟩ := ω
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1, h2, h3]
  · simp

theorem lemmaC1 (c : ℕ) (boxes : Fin c → Behavior IA IB OA OB) (i : Fin c)
    (hboxes : ∀ j, j ≠ i → IsNonSignaling (boxes j))
    (P' P'' : Behavior IA IB OA OB) (hP' : IsNonSignaling P') (hP'' : IsNonSignaling P'')
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (h' : TupleIC (Function.update boxes i P')) (h'' : TupleIC (Function.update boxes i P'')) :
    TupleIC (Function.update boxes i (lam • P' + (1 - lam) • P'')) := by
  classical
  intro n k d' pR π hpR hπ
  have hNS1 : ∀ j, IsNonSignaling (Function.update boxes i P' j) := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hP'
    · rw [Function.update_of_ne hj]; exact hboxes j hj
  have hNS0 : ∀ j, IsNonSignaling (Function.update boxes i P'' j) := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hP''
    · rw [Function.update_of_ne hj]; exact hboxes j hj
  have hd1 := h' n k d' pR π hpR hπ
  have hd0 := h'' n k d' pR π hpR hπ
  unfold deficit detLHS detRHS at hd1 hd0 ⊢
  -- LHS convexity
  have hL : ∀ s, cmi (detLaw (Function.update boxes i (lam • P' + (1 - lam) • P'')) pR π s) (fun ω => ω.1 s)
      (fun ω => π.guess s ω.2.2.2 ω.2.2.1) (fun ω => prefixOf ω.1 s) ≤
      lam * cmi (detLaw (Function.update boxes i P') pR π s) (fun ω => ω.1 s)
        (fun ω => π.guess s ω.2.2.2 ω.2.2.1) (fun ω => prefixOf ω.1 s) +
      (1 - lam) * cmi (detLaw (Function.update boxes i P'') pR π s) (fun ω => ω.1 s)
        (fun ω => π.guess s ω.2.2.2 ω.2.2.1) (fun ω => prefixOf ω.1 s) := by
    intro s
    have e : detLaw (Function.update boxes i (lam • P' + (1 - lam) • P'')) pR π s =
        fun ω => lam * detLaw (Function.update boxes i P') pR π s ω +
          (1 - lam) * detLaw (Function.update boxes i P'') pR π s ω := by
      funext ω; exact detLaw_mix boxes i P' P'' lam pR π s ω
    rw [e]
    exact cmi_convex lam h0 h1 _ _ (detLaw_nonneg _ hNS1 pR hpR π hπ s) (detLaw_nonneg _ hNS0 pR hpR π hπ s)
      _ _ _ (by rw [lawRpre _ hNS1 pR π hπ s, lawRpre _ hNS0 pR π hπ s])
  -- RHS concavity
  have hR : lam * mi (detAliceLaw (Function.update boxes i P') pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) +
      (1 - lam) * mi (detAliceLaw (Function.update boxes i P'') pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2) ≤
      mi (detAliceLaw (Function.update boxes i (lam • P' + (1 - lam) • P'')) pR π) (fun ω => (ω.1, ω.2.1))
        (fun ω => ω.2.2) := by
    have e : detAliceLaw (Function.update boxes i (lam • P' + (1 - lam) • P'')) pR π =
        fun ω => lam * detAliceLaw (Function.update boxes i P') pR π ω +
          (1 - lam) * detAliceLaw (Function.update boxes i P'') pR π ω := by
      funext ω; exact detAliceLaw_mix boxes i P' P'' lam pR π ω
    rw [e]
    exact mi_concave lam h0 h1 _ _ (detAlice_nonneg _ hNS1 pR hpR π hπ) (detAlice_nonneg _ hNS0 pR hpR π hπ)
      (detAlice_total _ hNS1 pR hpR π hπ) (detAlice_total _ hNS0 pR hpR π hπ) _ _
      (fun w => pR w.1 * ∏ j, margA (Function.update boxes i P' j) (w.2 j) (Strategy.inputOf (π.alice w.1) w.2 j))
      (fun w => pR w.1 * ∏ j, margA (Function.update boxes i P'' j) (w.2 j) (Strategy.inputOf (π.alice w.1) w.2 j))
      (fun w => mul_nonneg (hpR.1 _) (Finset.prod_nonneg (fun j _ => margA_nonneg _ (hNS1 j) _ _)))
      (fun w => mul_nonneg (hpR.1 _) (Finset.prod_nonneg (fun j _ => margA_nonneg _ (hNS0 j) _ _)))
      (fun m' w => π.chan w.1 w.2 m')
      (fun m' w => lawMW _ pR π m' w) (fun m' w => lawMW _ pR π m' w)
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hL s)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h1' : 0 ≤ 1 - lam := by linarith
  nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ -(∑ s, cmi (detLaw (Function.update boxes i P') pR π s)
      (fun ω => ω.1 s) (fun ω => π.guess s ω.2.2.2 ω.2.2.1) (fun ω => prefixOf ω.1 s) -
      mi (detAliceLaw (Function.update boxes i P') pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2))),
    mul_nonneg h1' (by linarith : (0:ℝ) ≤ -(∑ s, cmi (detLaw (Function.update boxes i P'') pR π s)
      (fun ω => ω.1 s) (fun ω => π.guess s ω.2.2.2 ω.2.2.1) (fun ω => prefixOf ω.1 s) -
      mi (detAliceLaw (Function.update boxes i P'') pR π) (fun ω => (ω.1, ω.2.1)) (fun ω => ω.2.2)))]

end Main

end C1

theorem solution {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB]
    (c : ℕ) (boxes : Fin c → Behavior IA IB OA OB) (i : Fin c)
    (hboxes : ∀ j, j ≠ i → IsNonSignaling (boxes j))
    (P' P'' : Behavior IA IB OA OB) (hP' : IsNonSignaling P') (hP'' : IsNonSignaling P'')
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (h' : TupleIC (Function.update boxes i P')) (h'' : TupleIC (Function.update boxes i P'')) :
    TupleIC (Function.update boxes i (lam • P' + (1 - lam) • P'')) :=
  C1.lemmaC1 c boxes i hboxes P' P'' hP' hP'' lam h0 h1 h' h''
