-- Prove2me | solution 1 for CityROM.ro_prf
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:39.492821+00:00
-- url     : https://prove2.me/submissions/04f0bcf2-e91d-467c-81b6-f4ce34a30acb

import Mathlib
import Definitions.hex_e7.hex_c7.Def_CityROM

namespace CityROM

open Classical

/-- Real indicator. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_of {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
lemma ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]
lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_or_le (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; split_ifs <;> simp_all
lemma ind_sub_le (p q : Prop) : ind p - ind q ≤ ind (p ∧ ¬ q) := by
  unfold ind; split_ifs <;> simp_all
lemma ind_eq_ite (p : Prop) [Decidable p] : ind p = if p then (1:ℝ) else 0 := by
  by_cases h : p <;> simp [ind, h]
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ ω, ind (E ω)) / Fintype.card Ω := by
  unfold prob ind
  congr 1
  rw [Finset.sum_boole]

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  rw [prob_eq_sum]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => ind_nonneg _) (Nat.cast_nonneg _)

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  rw [prob_eq_sum]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    calc (∑ ω, ind (E ω)) ≤ ∑ _ω : Ω, (1 : ℝ) := Finset.sum_le_sum fun _ _ => ind_le_one _
      _ = Fintype.card Ω := by simp

lemma prob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  rw [prob_eq_sum, prob_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_mono (h ω))
    (Nat.cast_nonneg _)

lemma prob_or_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob (fun ω => E ω ∨ F ω) ≤ prob E + prob F := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_or_le _ _)
    (Nat.cast_nonneg _)

lemma prob_sub_le {Ω : Type*} [Fintype Ω] (E F : Ω → Prop) :
    prob E - prob F ≤ prob (fun ω => E ω ∧ ¬ F ω) := by
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, ← sub_div, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => ind_sub_le _ _)
    (Nat.cast_nonneg _)

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω' → Prop) :
    prob (fun ω => F (e ω)) = prob F := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω' => ind (F ω'))

lemma prob_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Prop) :
    prob (fun _ : Ω => p) = ind p := by
  rw [prob_eq_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- Probability over a product as the average of the fibre probabilities. -/
lemma prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / Fintype.card α := by
  simp only [prob_eq_sum, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm]

/-- Average of values bounded by `c` is bounded by `c`. -/
lemma avg_le {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ a, f a ≤ c) :
    (∑ a, f a) / Fintype.card α ≤ c := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · simp [h0, hc]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc (∑ a, f a) ≤ ∑ _a : α, c := Finset.sum_le_sum fun a _ => h a
      _ = c * Fintype.card α := by simp [mul_comm]

lemma prob_prod_le {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ a, prob (fun b => E (a, b)) ≤ c) : prob E ≤ c := by
  rw [prob_prod]; exact avg_le _ c hc h

/-- Splitting a uniform function at one coordinate. -/
lemma sum_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (g : (I → R) → ℝ) (hg : ∀ f w, g (Function.update f i w) = g f) (v : R) :
    ∑ f : I → R, ind (f i = v) * g f = (∑ f : I → R, g f) / Fintype.card R := by
  have key : ∀ v', ∑ f : I → R, ind (f i = v') * g f = ∑ f : I → R, ind (f i = v) * g f := by
    intro v'
    let φ : (I → R) ≃ (I → R) :=
      { toFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        invFun := fun f => Function.update f i (Equiv.swap v v' (f i))
        left_inv := fun f => by simp
        right_inv := fun f => by simp }
    rw [← Equiv.sum_comp φ]
    apply Finset.sum_congr rfl
    intro f _
    simp only [φ, Equiv.coe_fn_mk, Function.update_self, hg]
    congr 1
    apply ind_congr
    constructor
    · intro h
      have := congrArg (Equiv.swap v v') h
      simpa using this
    · intro h; rw [h]; simp
  have hsum : ∑ f : I → R, g f = ∑ v' : R, ∑ f : I → R, ind (f i = v') * g f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul]
    have : ∑ v' : R, ind (f i = v') = 1 := by
      unfold ind
      rw [Finset.sum_ite_eq]; simp
    rw [this, one_mul]
  rw [hsum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card R : ℝ) ≠ 0 := by
    haveI : Nonempty R := ⟨v⟩
    exact_mod_cast (Fintype.card_ne_zero (α := R))
  field_simp

lemma prob_split {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] (i : I)
    (G : (I → R) → R → Prop) (hG : ∀ f w v, G (Function.update f i w) v ↔ G f v) :
    prob (fun f => G f (f i)) = (∑ v, prob (fun f => G f v)) / Fintype.card R := by
  simp only [prob_eq_sum]
  have h1 : ∀ f : I → R, ind (G f (f i)) = ∑ v : R, ind (f i = v) * ind (G f v) := by
    intro f
    rw [Finset.sum_eq_single (f i)]
    · simp [ind_of]
    · intro b _ hb; rw [ind_of_not (Ne.symm hb), zero_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [fun v => sum_split i (fun f => ind (G f v)) (fun f w => ind_congr (hG f w v)) v]
  rw [Finset.sum_div, Finset.sum_div]
  apply Finset.sum_congr rfl; intro v _
  ring

lemma sum_ind_le_card {R : Type} [Fintype R] [DecidableEq R] (P : R → Prop) (s : Finset R)
    (h : ∀ v, P v → v ∈ s) : (∑ v : R, ind (P v)) ≤ s.card := by
  calc (∑ v : R, ind (P v)) ≤ ∑ v : R, ind (v ∈ s) :=
        Finset.sum_le_sum fun v _ => ind_mono (h v)
    _ = s.card := by
        simp only [ind_eq_ite]; simp

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

namespace OComp

variable {Q R α : Type}

/-- Queries made by `c` against the function `H`. -/
def trace (H : Q → R) : OComp Q R α → List Q
  | .ret _ => []
  | .query x k => x :: trace H (k (H x))

lemma trace_length (H : Q → R) (c : OComp Q R α) :
    ∀ n, c.Bounded n → (c.trace H).length ≤ n := by
  induction c with
  | ret a => intros; simp [trace]
  | query x k ih =>
    intro n hb
    simp only [Bounded, NumQ, if_true] at hb
    have := ih (H x) (n - 1) (hb.2 (H x))
    simp only [trace, List.length_cons]; omega

lemma eval_eq_of_trace (H1 H2 : Q → R) (c : OComp Q R α)
    (h : ∀ x ∈ c.trace H2, H1 x = H2 x) : c.eval H1 = c.eval H2 := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    simp only [trace, List.mem_cons] at h
    simp only [eval]
    rw [h x (Or.inl rfl)]
    exact ih _ (fun y hy => h y (Or.inr hy))

/-- Run hits a bad (state, query) pair. -/
def hitsBad {S : Type} (O : S → Q → R × S) (bad : S → Q → Prop) : OComp Q R α → S → Prop
  | .ret _, _ => False
  | .query x k, s => bad s x ∨ hitsBad O bad (k (O s x).1) (O s x).2

lemma run_until_bad {S1 S2 : Type} (O1 : S1 → Q → R × S1) (O2 : S2 → Q → R × S2)
    (Rel : S1 → S2 → Prop) (bad : S2 → Q → Prop)
    (h : ∀ s1 s2 x, Rel s1 s2 → ¬ bad s2 x →
      (O1 s1 x).1 = (O2 s2 x).1 ∧ Rel (O1 s1 x).2 (O2 s2 x).2)
    (c : OComp Q R α) : ∀ s1 s2, Rel s1 s2 → ¬ hitsBad O2 bad c s2 →
      (run O1 c s1).1 = (run O2 c s2).1 ∧ Rel (run O1 c s1).2 (run O2 c s2).2 := by
  induction c with
  | ret a => intro s1 s2 hr _; exact ⟨rfl, hr⟩
  | query x k ih =>
    intro s1 s2 hr hb
    simp only [hitsBad, not_or] at hb
    obtain ⟨he, hr'⟩ := h s1 s2 x hr hb.1
    simp only [run]
    rw [he]
    exact ih _ _ _ hr' hb.2

lemma hitsBad_mono {S : Type} (O : S → Q → R × S) (b1 b2 : S → Q → Prop)
    (h : ∀ s x, b1 s x → b2 s x) (c : OComp Q R α) :
    ∀ s, hitsBad O b1 c s → hitsBad O b2 c s := by
  induction c with
  | ret a => intro s h; exact h
  | query x k ih =>
    intro s hb
    simp only [hitsBad] at hb ⊢
    rcases hb with hb | hb
    · exact Or.inl (h s x hb)
    · exact Or.inr (ih _ _ hb)

lemma hitsBad_or {S : Type} (O : S → Q → R × S) (b1 b2 : S → Q → Prop) (c : OComp Q R α) :
    ∀ s, hitsBad O (fun s x => b1 s x ∨ b2 s x) c s → hitsBad O b1 c s ∨ hitsBad O b2 c s := by
  induction c with
  | ret a => intro s h; exact absurd h id
  | query x k ih =>
    intro s hb
    simp only [hitsBad] at hb ⊢
    rcases hb with (hb | hb) | hb
    · exact Or.inl (Or.inl hb)
    · exact Or.inr (Or.inl hb)
    · rcases ih _ _ hb with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

end OComp

lemma prob_abs_sub_le {Ω : Type*} [Fintype Ω] (E1 E2 B : Ω → Prop)
    (h : ∀ w, (E1 w ↔ E2 w) ∨ B w) : |prob E1 - prob E2| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le E2 E1
    have h2 : prob (fun w => E2 w ∧ ¬ E1 w) ≤ prob B := by
      apply prob_mono
      intro w hw
      rcases h w with h' | h'
      · exact absurd (h'.mpr hw.1) hw.2
      · exact h'
    linarith
  · have := prob_sub_le E1 E2
    have h2 : prob (fun w => E1 w ∧ ¬ E2 w) ≤ prob B := by
      apply prob_mono
      intro w hw
      rcases h w with h' | h'
      · exact absurd (h'.mp hw.1) hw.2
      · exact h'
    linarith

lemma abs_sub_le_two {a b c e1 e2 : ℝ} (h1 : |a - c| ≤ e1) (h2 : |b - c| ≤ e2) :
    |a - b| ≤ e1 + e2 := by
  calc |a - b| = |(a - c) - (b - c)| := by ring_nf
    _ ≤ |a - c| + |b - c| := abs_sub _ _
    _ ≤ e1 + e2 := add_le_add h1 h2

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section Prf

variable {K X Y : Type} [Fintype K] [Fintype X] [Fintype Y] [DecidableEq K] [DecidableEq X]

/-- Count of keys hit by a fixed list of queries. -/
lemma prob_key_hit (tr : List (X ⊕ (K × X))) (q : ℕ) (hq : tr.length ≤ q) :
    prob (fun k : K => ∃ x ∈ tr, ∃ x', x = Sum.inr (k, x')) ≤ (q : ℝ) / Fintype.card K := by
  rw [prob_eq_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let f : X ⊕ (K × X) → Option K := fun x => match x with
    | Sum.inl _ => none
    | Sum.inr p => some p.1
  have hs : ∀ k, (∃ x ∈ tr, ∃ x', x = Sum.inr (k, x')) → k ∈ (tr.filterMap f).toFinset := by
    rintro k ⟨x, hx, x', rfl⟩
    simp only [List.mem_toFinset, List.mem_filterMap]
    exact ⟨_, hx, rfl⟩
  calc (∑ k : K, ind (∃ x ∈ tr, ∃ x', x = Sum.inr (k, x')))
      ≤ ∑ k : K, ind (k ∈ (tr.filterMap f).toFinset) :=
        Finset.sum_le_sum fun k _ => ind_mono (hs k)
    _ ≤ ((tr.filterMap f).toFinset.card : ℝ) := sum_ind_le_card _ _ (fun _ h => h)
    _ ≤ q := by
        have h1 := List.toFinset_card_le (tr.filterMap f)
        have h2 := List.length_filterMap_le f tr
        exact_mod_cast le_trans h1 (le_trans h2 hq)

/-- Row reprogramming involution. -/
def prfPsi {Ω : Type} (w : Ω × K × (K × X → Y) × (X → Y)) : Ω × K × (K × X → Y) × (X → Y) :=
  (w.1, w.2.1, fun p => if p.1 = w.2.1 then w.2.2.2 p.2 else w.2.2.1 p,
    fun x => w.2.2.1 (w.2.1, x))

lemma prfPsi_invol {Ω : Type} : Function.Involutive (prfPsi (K := K) (X := X) (Y := Y) (Ω := Ω)) := by
  intro w
  obtain ⟨a, k, H, ρ⟩ := w
  simp only [prfPsi, Prod.mk.injEq, true_and]
  constructor
  · funext p
    by_cases hp : p.1 = k
    · simp only [hp, if_true]; rw [← hp]
    · simp [hp]
  · funext x; simp

theorem ro_prf_proof (q : ℕ) (A : OAdv Unit (X ⊕ (K × X)) Y Bool) (hA : A.Bounded q) :
    advPRF A ≤ (q : ℝ) / Fintype.card K := by
  unfold advPRF
  let e := Function.Involutive.toPerm _ (prfPsi_invol (K := K) (X := X) (Y := Y) (Ω := A.Ω))
  rw [← prob_equiv e]
  let B : A.Ω × K × (K × X → Y) × (X → Y) → Prop := fun w =>
    ∃ x ∈ (A.comp w.1 ()).trace (prfO w.2.2.1 w.2.1 w.2.2.2 true), ∃ x', x = Sum.inr (w.2.1, x')
  refine le_trans (prob_abs_sub_le _ _ B ?_) ?_
  · intro w
    by_cases hb : B w
    · exact Or.inr hb
    · left
      obtain ⟨a, k, H, ρ⟩ := w
      have : (A.comp a ()).eval (prfO (e (a, k, H, ρ)).2.2.1 (e (a, k, H, ρ)).2.1
          (e (a, k, H, ρ)).2.2.2 false) = (A.comp a ()).eval (prfO H k ρ true) := by
        apply OComp.eval_eq_of_trace
        intro x hx
        cases x with
        | inl x => simp [e, prfPsi, prfO]
        | inr p =>
          have hp : p.1 ≠ k := by
            intro hp; exact hb ⟨_, hx, p.2, by rw [← hp]⟩
          simp [e, prfPsi, prfO, hp]
      rw [show (e (a, k, H, ρ)).1 = a from rfl, this]
  · have hc0 : (0 : ℝ) ≤ (q : ℝ) / Fintype.card K := by positivity
    apply prob_prod_le _ _ hc0
    intro a
    rw [← prob_equiv (Equiv.prodComm ((K × X → Y) × (X → Y)) K)]
    apply prob_prod_le _ _ hc0
    intro hr
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, B]
    have hO : ∀ k k', prfO hr.1 k hr.2 true = prfO hr.1 k' hr.2 true := by
      intro k k'; funext x; cases x <;> rfl
    rcases isEmpty_or_nonempty K with hK | hne
    · rw [prob_eq_sum]; simp
    · obtain ⟨k0⟩ := hne
      simp only [hO _ k0]
      exact prob_key_hit _ q (OComp.trace_length _ _ q (hA a ()))

end Prf

end CityROM

open CityROM in
theorem solution {K X Y : Type} [Fintype K] [Fintype X] [Fintype Y] [DecidableEq K]
    [DecidableEq X] (q : ℕ) (A : OAdv Unit (X ⊕ (K × X)) Y Bool) (hA : A.Bounded q) :
    advPRF A ≤ (q : ℝ) / Fintype.card K :=
  ro_prf_proof q A hA
