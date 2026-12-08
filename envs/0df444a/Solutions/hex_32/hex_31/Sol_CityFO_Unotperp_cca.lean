-- Prove2me | solution 1 for CityFO.Unotperp_cca
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:18.071174+00:00
-- url     : https://prove2.me/submissions/4e525353-9f47-46bb-8223-dc88340aa7a1

import Mathlib
import Definitions.hex_be.hex_b4.Def_CityFO

-- ===== Prob =====

namespace CityFO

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

lemma prob_marg_right {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (E : β → Prop) :
    prob (fun x : α × β => E x.2) = prob E := by
  rw [prob_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

lemma prob_le_of_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) (f : Ω → ℝ)
    (h : ∀ ω, ind (E ω) ≤ f ω) : prob E ≤ (∑ ω, f ω) / Fintype.card Ω := by
  rw [prob_eq_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma prob_empty_type {Ω : Type*} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  simp [prob]

lemma abs_prob_sub_le {Ω : Type*} [Fintype Ω] (E F B : Ω → Prop)
    (h : ∀ ω, ¬ B ω → (E ω ↔ F ω)) : |prob E - prob F| ≤ prob B := by
  rw [abs_le]
  constructor
  · have := prob_sub_le F E
    have h2 : prob (fun ω => F ω ∧ ¬ E ω) ≤ prob B := prob_mono fun ω hω => by
      by_contra hb; exact hω.2 ((h ω hb).2 hω.1)
    linarith
  · have := prob_sub_le E F
    have h2 : prob (fun ω => E ω ∧ ¬ F ω) ≤ prob B := prob_mono fun ω hω => by
      by_contra hb; exact hω.2 ((h ω hb).1 hω.1)
    linarith

end CityFO

-- ===== OC =====

namespace CityFO

open Classical

namespace OComp
variable {Q R α β : Type}

@[simp] lemma eval_ret (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).eval O = a := rfl
@[simp] lemma eval_query (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).eval O = (k (O q)).eval O := rfl
@[simp] lemma queries_ret (O : Q → R) (a : α) : (OComp.ret a : OComp Q R α).queries O = [] := rfl
@[simp] lemma queries_query (O : Q → R) (q : Q) (k : R → OComp Q R α) :
    (OComp.query q k).queries O = q :: (k (O q)).queries O := rfl
@[simp] lemma bind_ret' (a : α) (f : α → OComp Q R β) : (OComp.ret a).bind f = f a := rfl
@[simp] lemma bind_query (q : Q) (k : R → OComp Q R α) (f : α → OComp Q R β) :
    (OComp.query q k).bind f = .query q (fun r => (k r).bind f) := rfl

lemma eval_bind (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).eval O = (f (c.eval O)).eval O := by
  induction c with
  | ret a => rfl
  | query q k ih => exact ih (O q)

lemma queries_bind (O : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind f).queries O = c.queries O ++ (f (c.eval O)).queries O := by
  induction c with
  | ret a => rfl
  | query q k ih => simp [ih]

/-- Simulation against a function oracle is a stateful run. -/
lemma eval_sim {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) (O : Q' → R')
    (c : OComp Q R α) (s : S) :
    (OComp.sim h c s).eval O = c.run (fun s q => (h s q).eval O) s := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih =>
    simp only [OComp.sim, OComp.run]
    rw [eval_bind]
    exact ih _ _

/-- Runs against a stateless oracle with a state that is threaded but ignored. -/
lemma run_fst_eq_eval {S : Type} (O : Q → R) (u : S → Q → S) (c : OComp Q R α) (s : S) :
    (c.run (fun s q => (O q, u s q)) s).1 = c.eval O := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih => exact ih _ _

lemma eval_congr_noBad (O₁ O₂ : Q → R) (bad : Q → Prop) (h : ∀ q, ¬ bad q → O₁ q = O₂ q)
    (c : OComp Q R α) (hc : ∀ q ∈ c.queries O₁, ¬ bad q) :
    c.eval O₁ = c.eval O₂ ∧ c.queries O₁ = c.queries O₂ := by
  induction c with
  | ret a => simp
  | query q k ih =>
    simp only [queries_query, List.mem_cons, forall_eq_or_imp] at hc
    have hq := h q hc.1
    simp only [eval_query, queries_query, hq]
    rw [hq] at hc
    obtain ⟨h1, h2⟩ := ih (O₂ q) hc.2
    exact ⟨h1, by rw [h2]⟩

lemma bounded_mono {p : Q → Bool} (c : OComp Q R α) {n m : ℕ} (h : c.Bounded p n)
    (hnm : n ≤ m) : c.Bounded p m := by
  induction c generalizing n m with
  | ret a => trivial
  | query q k ih =>
    simp only [OComp.Bounded] at h ⊢
    split_ifs at h ⊢ with hq
    · exact ⟨by omega, fun r => ih r (h.2 r) (by omega)⟩
    · exact fun r => ih r (h r) hnm

lemma bounded_bind {p : Q → Bool} (c : OComp Q R α) (f : α → OComp Q R β) {a b : ℕ}
    (hc : c.Bounded p a) (hf : ∀ x, (f x).Bounded p b) : (c.bind f).Bounded p (a + b) := by
  induction c generalizing a with
  | ret x => exact bounded_mono _ (hf x) (by omega)
  | query q k ih =>
    simp only [bind_query, OComp.Bounded] at hc ⊢
    split_ifs at hc ⊢ with hq
    · refine ⟨by omega, fun r => ?_⟩
      have := ih r (hc.2 r)
      rwa [show a - 1 + b = a + b - 1 by omega] at this
    · exact fun r => ih r (hc r)

lemma bounded_ret {p : Q → Bool} (a : α) (n : ℕ) : (OComp.ret a : OComp Q R α).Bounded p n :=
  trivial

/-- Query budget of a simulation, with two weighted inner predicates. -/
lemma bounded_sim {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) (p : Q' → Bool)
    (p1 p2 : Q → Bool) (a b : ℕ)
    (hh : ∀ s q, (h s q).Bounded p ((if p1 q then a else 0) + (if p2 q then b else 0)))
    (c : OComp Q R α) (n1 n2 : ℕ) (hc1 : c.Bounded p1 n1) (hc2 : c.Bounded p2 n2) (s : S) :
    (OComp.sim h c s).Bounded p (a * n1 + b * n2) := by
  induction c generalizing n1 n2 s with
  | ret x => trivial
  | query q k ih =>
    simp only [OComp.sim]
    simp only [OComp.Bounded] at hc1 hc2
    have key : ∀ m1 m2 : ℕ, (∀ r, (k r).Bounded p1 m1) → (∀ r, (k r).Bounded p2 m2) →
        (if p1 q then a else 0) + (if p2 q then b else 0) + (a * m1 + b * m2) ≤ a * n1 + b * n2 →
        ((h s q).bind fun rs => OComp.sim h (k rs.1) rs.2).Bounded p (a * n1 + b * n2) := by
      intro m1 m2 h1 h2 hle
      exact bounded_mono _ (bounded_bind _ _ (hh s q) (fun rs => ih rs.1 m1 m2 (h1 _) (h2 _) _)) hle
    split_ifs at hc1 hc2 with e1 e2 e2
    · exact key (n1 - 1) (n2 - 1) hc1.2 hc2.2 (by simp [e1, e2]; nlinarith [hc1.1, hc2.1, Nat.sub_add_cancel hc1.1, Nat.sub_add_cancel hc2.1])
    · exact key (n1 - 1) n2 hc1.2 hc2 (by simp [e1, e2]; nlinarith [hc1.1, Nat.sub_add_cancel hc1.1])
    · exact key n1 (n2 - 1) hc1 hc2.2 (by simp [e1, e2]; nlinarith [hc2.1, Nat.sub_add_cancel hc2.1])
    · exact key n1 n2 hc1 hc2 (by simp [e1, e2])

/-- Bounded ⇒ at most `n` matching queries on the path. -/
lemma countP_queries_le {p : Q → Bool} (O : Q → R) (c : OComp Q R α) {n : ℕ}
    (hc : c.Bounded p n) : (c.queries O).countP p ≤ n := by
  induction c generalizing n with
  | ret a => simp
  | query q k ih =>
    simp only [OComp.Bounded] at hc
    simp only [queries_query, List.countP_cons]
    by_cases hq : p q = true
    · rw [if_pos hq] at hc
      have := ih (O q) (hc.2 (O q)); simp [hq]; omega
    · rw [if_neg hq] at hc
      have := ih (O q) (hc (O q)); simp [hq]; omega

end OComp

end CityFO

-- ===== Easy =====

namespace CityFO

open Classical

theorem until_bad' {Q R W : Type} [Fintype W] (c : W → OComp Q R Bool) (O₁ O₂ : W → Q → R)
    (bad : W → Q → Prop) (h : ∀ w q, ¬ bad w q → O₁ w q = O₂ w q) :
    |prob (fun w => (c w).eval (O₁ w) = true) - prob (fun w => (c w).eval (O₂ w) = true)| ≤
      prob (fun w => ∃ q ∈ (c w).queries (O₁ w), bad w q) := by
  apply abs_prob_sub_le
  intro w hw
  push Not at hw
  rw [(OComp.eval_congr_noBad (O₁ w) (O₂ w) (bad w) (h w) (c w) hw).1]

lemma prob_mem_finset {M : Type} [Fintype M] (S : Finset M) :
    prob (fun s : M => s ∈ S) = (S.card : ℝ) / Fintype.card M := by
  unfold prob; congr 2; congr 1; ext; simp

theorem guess_gen {I Q R α W M : Type} [Fintype W] [Fintype M] (A : OAdv I Q R α)
    (inp : W → I) (O : W → Q → R) (f : Q → M) (p : Q → Bool) (q : ℕ) (hA : A.Bounded p q) :
    prob (fun x : A.Ω × W × M =>
      ∃ y ∈ (A.comp x.1 (inp x.2.1)).queries (O x.2.1), p y = true ∧ f y = x.2.2) ≤
      (q : ℝ) / Fintype.card M := by
  let e : (A.Ω × W) × M ≃ A.Ω × W × M := Equiv.prodAssoc _ _ _
  rw [← prob_equiv e]
  apply prob_prod_le _ _ (by positivity)
  intro a
  let L := (A.comp a.1 (inp a.2)).queries (O a.2)
  have hsub : ∀ s : M, (∃ y ∈ L, p y = true ∧ f y = s) ↔ s ∈ ((L.filter p).map f).toFinset := by
    intro s; simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨y, hy, hp, hf⟩; exact ⟨y, ⟨hy, hp⟩, hf⟩
    · rintro ⟨y, ⟨hy, hp⟩, hf⟩; exact ⟨y, hy, hp, hf⟩
  calc prob (fun b : M => ∃ y ∈ (A.comp (e (a, b)).1 (inp (e (a, b)).2.1)).queries
          (O (e (a, b)).2.1), p y = true ∧ f y = (e (a, b)).2.2)
      = prob (fun s : M => s ∈ ((L.filter p).map f).toFinset) := prob_congr fun s => hsub s
    _ = (((L.filter p).map f).toFinset.card : ℝ) / Fintype.card M := prob_mem_finset _
    _ ≤ (q : ℝ) / Fintype.card M := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have h1 := List.toFinset_card_le ((L.filter p).map f)
      have h2 : (L.filter p).length ≤ q := by
        rw [← List.countP_eq_length_filter]
        exact OComp.countP_queries_le _ _ (hA a.1 (inp a.2))
      simp at h1
      exact_mod_cast le_trans h1 h2

theorem query_guess' {I Q R α W M : Type} [Fintype W] [Fintype M] (A : OAdv I Q R α)
    (inp : W → I) (O : W → Q → R) (f : Q → M) (q : ℕ) (hA : A.Bounded (fun _ => true) q) :
    prob (fun x : A.Ω × W × M =>
      ∃ y ∈ (A.comp x.1 (inp x.2.1)).queries (O x.2.1), f y = x.2.2) ≤
      (q : ℝ) / Fintype.card M := by
  have := guess_gen A inp O f (fun _ => true) q hA
  simpa using this

end CityFO

-- ===== UA =====

namespace CityFO

open Classical

section StepA
variable {KC RC PK SK M CT K X Y : Type}

/-- Step A: the real-key and random-key worlds differ only once `H(m*, c*)` is queried. -/
theorem stepA [DecidableEq X] [Fintype X] [Fintype Y] [DecidableEq M] [Fintype M]
    [DecidableEq CT] [Fintype CT] [Fintype K] [Nonempty K] [Fintype KC] [Fintype RC]
    (Kf : (X → Y) → (M × CT → K) → KEM KC (M × RC) PK SK K CT)
    (hkey : ∀ g h h', (Kf g h).keygen = (Kf g h').keygen)
    (henc1 : ∀ g h h' pk mr, ((Kf g h).encap pk mr).1 = ((Kf g h').encap pk mr).1)
    (henc2 : ∀ g h pk mr, ((Kf g h).encap pk mr).2 = h (mr.1, ((Kf g h).encap pk mr).1))
    (hdec : ∀ g h h' sk c, (∀ m, h (m, c) = h' (m, c)) → (Kf g h).decap sk c = (Kf g h').decap sk c)
    (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool) :
    advCCA Kf B ≤ prob (fun w : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K =>
      ∃ q ∈ (B.comp w.1 (((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1,
          ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).1,
          w.2.2.2.2.2)).queries
        (kemO Kf w.2.1 w.2.2.1 ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).2
          ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).1),
        q = .inr (.inl (w.2.2.2.2.1.1,
          ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).1))) := by
  let W := B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K
  let h0 : M × CT → K := fun _ => Classical.arbitrary K
  let pt : W → M × CT := fun w =>
    (w.2.2.2.2.1.1, ((Kf w.2.1 h0).encap ((Kf w.2.1 h0).keygen w.2.2.2.1).1 w.2.2.2.2.1).1)
  have hpt : ∀ w : W, ∀ h, pt w = (w.2.2.2.2.1.1,
      ((Kf w.2.1 h).encap ((Kf w.2.1 h).keygen w.2.2.2.1).1 w.2.2.2.2.1).1) := by
    intro w h
    simp only [pt]
    rw [hkey w.2.1 h0 h, henc1 w.2.1 h0 h]
  let φ : W → W := fun w =>
    (w.1, w.2.1, Function.update w.2.2.1 (pt w) w.2.2.2.2.2, w.2.2.2.1, w.2.2.2.2.1,
      w.2.2.1 (pt w))
  have hφ : Function.Involutive φ := by
    intro w
    simp only [φ, pt]
    ext <;> simp
  let e : W ≃ W := hφ.toPerm
  unfold advCCA
  have hP0 : prob (fun w : W => kemOut Kf B false w = true) =
      prob (fun w : W => kemOut Kf B false (φ w) = true) :=
    (prob_equiv e (fun w => kemOut Kf B false w = true)).symm
  rw [hP0]
  apply abs_prob_sub_le
  intro w hw
  push Not at hw
  obtain ⟨ω, g, h, kc, mr, k⟩ := w
  have hp := hpt (ω, g, h, kc, mr, k) h
  simp only at hp hw
  set p := pt (ω, g, h, kc, mr, k) with hpdef
  have hkey' : (Kf g (Function.update h p k)).keygen kc = (Kf g h).keygen kc := by rw [hkey]
  have hcs : ((Kf g (Function.update h p k)).encap ((Kf g h).keygen kc).1 mr).1 =
      ((Kf g h).encap ((Kf g h).keygen kc).1 mr).1 := henc1 _ _ _ _ _
  have hk0 : ((Kf g (Function.update h p k)).encap ((Kf g h).keygen kc).1 mr).2 = k := by
    rw [henc2, hcs, ← hp]; simp
  simp only [kemOut, φ, ← hpdef, hkey', Bool.false_eq_true, if_false, if_true]
  rw [hcs, hk0]
  set pk := ((Kf g h).keygen kc).1
  set cs := ((Kf g h).encap pk mr).1
  have := OComp.eval_congr_noBad (kemO Kf g h ((Kf g h).keygen kc).2 cs)
    (kemO Kf g (Function.update h p k) ((Kf g h).keygen kc).2 cs)
    (fun q => q = .inr (.inl p)) ?_ (B.comp ω (pk, cs, k)) ?_
  · rw [this.1]
  · intro q hq
    rcases q with x | z | c
    · rfl
    · simp only [kemO]
      have : z ≠ p := fun h' => hq (by rw [h'])
      rw [Function.update_of_ne this]
    · simp only [kemO]
      split_ifs with hc
      · rfl
      · congr 2
        apply hdec
        intro m
        have : (m, c) ≠ p := by
          intro h'; apply hc; rw [hp] at h'; exact (Prod.mk.inj h').2
        rw [Function.update_of_ne this]
  · intro q hq h'
    exact hw q hq (by rw [h', hp])

end StepA

end CityFO

-- ===== UB =====

namespace CityFO

open Classical

lemma prob_marg_left {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun x : α × β => E x.1) = prob E := by
  rw [← prob_equiv (Equiv.prodComm β α)]
  simp only [Equiv.prodComm_apply, Prod.fst_swap]
  exact prob_marg_right E

section U
variable {KC RC PK SK M CT K X Y : Type}

/-- The coupling of `redU`'s coins `(h', d)` with a random oracle `H`. -/
def swapHD [DecidableEq M] (u : CT → Option M) (hd : (M × CT → K) × (CT → K)) :
    (M × CT → K) × (CT → K) :=
  (fun mc => if u mc.2 = some mc.1 then hd.2 mc.2 else hd.1 mc,
   fun c => match u c with
    | some m => hd.1 (m, c)
    | none => hd.2 c)

lemma swapHD_invol [DecidableEq M] (u : CT → Option M) (hd : (M × CT → K) × (CT → K)) :
    swapHD u (swapHD u hd) = hd := by
  obtain ⟨h, d⟩ := hd
  simp only [swapHD, Prod.mk.injEq]
  constructor
  · funext mc
    obtain ⟨m, c⟩ := mc
    simp only
    rcases hu : u c with _ | m'
    · simp
    · by_cases hm : m' = m
      · subst hm; simp
      · simp [hm]
  · funext c
    rcases hu : u c with _ | m'
    · simp [hu]
    · simp [hu]

lemma run_record_some {Q R α : Type} (O : Option M → Q → R × Option M) (A : Q → R)
    (h1 : ∀ s q, (O s q).1 = A q) (h2 : ∀ x q, (O (some x) q).2 = some x)
    (c : OComp Q R α) (x : M) : c.run O (some x) = (c.eval A, some x) := by
  induction c with
  | ret a => rfl
  | query q k ih =>
    simp only [OComp.run, OComp.eval, h1, h2]
    exact ih _

lemma run_record {Q R α : Type} (O : Option M → Q → R × Option M) (A : Q → R)
    (gq : Q → Option M)
    (h1 : ∀ s q, (O s q).1 = A q) (h2 : ∀ x q, (O (some x) q).2 = some x)
    (h3 : ∀ q, (O none q).2 = gq q) (c : OComp Q R α) :
    c.run O none = (c.eval A, (c.queries A).findSome? gq) := by
  induction c with
  | ret a => rfl
  | query q k ih =>
    simp only [OComp.run, OComp.eval, OComp.queries, h1, h3]
    rcases hg : gq q with _ | x
    · simp only [List.findSome?_cons, hg]; exact ih _
    · simp only [List.findSome?_cons, hg]
      exact run_record_some O A h1 h2 _ x

lemma findSome_eq {Q : Type} (gq : Q → Option M) (L : List Q) (x : Q) (m : M) (hx : x ∈ L)
    (hgx : gq x = some m) (huniq : ∀ y m', gq y = some m' → m' = m) :
    L.findSome? gq = some m := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    simp only [List.findSome?_cons]
    rcases hy : gq y with _ | m'
    · simp only
      rcases List.mem_cons.mp hx with h | h
      · subst h; rw [hgx] at hy; simp at hy
      · exact ih h
    · simp only; rw [huniq y m' hy]

/-- The answer of `redU`'s handler (it does not depend on the state). -/
def uAns [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (O : OWQ X M CT → OWR Y) (q : KQ X (M × CT) CT) : KR Y K :=
  ((uH e h d cs none q).eval O).1

lemma uH_fst [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (O : OWQ X M CT → OWR Y) (st : Option M) (q : KQ X (M × CT) CT) :
    ((uH e h d cs st q).eval O).1 = uAns e h d cs O q := by
  unfold uAns
  rcases q with x | mc | c
  · simp only [uH, OComp.eval_query]; split <;> rfl
  · rfl
  · cases e <;> rfl

lemma uH_snd_some [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (O : OWQ X M CT → OWR Y) (x : M) (q : KQ X (M × CT) CT) :
    ((uH e h d cs (some x) q).eval O).2 = some x := by
  rcases q with x | mc | c
  · simp only [uH, OComp.eval_query]; split <;> rfl
  · rfl
  · cases e <;> rfl

/-- `redU`'s output as a function of the query transcript. -/
lemma redU_out [DecidableEq M] [Fintype M] [Nonempty M] [DecidableEq CT] [Fintype CT]
    [Fintype K] [Nonempty K] (e : Bool) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (ω : B.Ω) (h : M × CT → K) (d : CT → K) (k : K) (m0 : M) (pk : PK) (cs : CT)
    (O : OWQ X M CT → OWR Y) :
    ((redU e B).comp (ω, h, d, k, m0) (pk, cs)).eval O =
      (((B.comp ω (pk, cs, k)).queries (uAns e h d cs O)).findSome?
        (fun q => ((uH e h d cs none q).eval O).2)).getD m0 := by
  show ((OComp.sim (uH e h d cs) (B.comp ω (pk, cs, k)) none).bind
      (fun p => .ret (p.2.getD m0))).eval O = _
  rw [OComp.eval_bind, OComp.eval_ret, OComp.eval_sim]
  rw [run_record _ (uAns e h d cs O) _ (fun s q => uH_fst e h d cs O s q)
    (fun x q => uH_snd_some e h d cs O x q) (fun q => rfl)]

/-- Under the coupling, the real `U^⊥` oracle with `H = (swapHD u (h', d)).1` is `redU`'s
simulation. -/
lemma uperp_oracle [DecidableEq M] [DecidableEq CT] (F : (X → Y) → PKE KC RC PK SK M CT)
    (g : X → Y) (h : M × CT → K) (d : CT → K) (sk : SK) (cs : CT) (q : KQ X (M × CT) CT) :
    kemO (Uperp F) g (swapHD ((F g).dec sk) (h, d)).1 sk cs q =
      uAns true h d cs (owO F g sk cs) q := by
  unfold uAns
  rcases q with x | mc | c
  · rfl
  · simp only [kemO, uH, owO, OComp.eval_query, OComp.eval_ret, bitOf, swapHD]
    by_cases hc : (F g).dec sk mc.2 = some mc.1 <;> simp [hc]
  · simp only [kemO, uH, owO, OComp.eval_query, OComp.eval_ret, bitOf, swapHD, Uperp,
      if_true]
    by_cases hc : c = cs
    · simp [hc]
    · simp only [hc, if_false, ne_eq, not_false_eq_true, true_and]
      rcases hu : (F g).dec sk c with _ | m
      · simp
      · simp

end U

end CityFO

-- ===== UPerp =====

namespace CityFO

open Classical

namespace OComp
lemma bounded_false {Q R α : Type} (c : OComp Q R α) (n : ℕ) : c.Bounded (fun _ => false) n := by
  induction c with
  | ret a => trivial
  | query q k ih => simp only [OComp.Bounded]; exact fun r => ih r
end OComp

section U
variable {KC RC PK SK M CT K X Y : Type}

lemma uH_costG [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (s : Option M) (q : KQ X (M × CT) CT) :
    (uH (Y := Y) e h d cs s q).Bounded owIsG
      ((if kIsG q then 1 else 0) + (if (fun _ => false) q then 0 else 0)) := by
  rcases q with x | mc | c
  · simp only [uH, OComp.Bounded, owIsG, kIsG, if_true]
    refine ⟨by norm_num, fun r => ?_⟩; split <;> trivial
  · simp only [uH, OComp.Bounded, owIsG, kIsG]; simp
  · cases e <;> simp [uH, OComp.Bounded, owIsG, kIsG]

lemma uH_costP [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (s : Option M) (q : KQ X (M × CT) CT) :
    (uH (Y := Y) e h d cs s q).Bounded owIsP
      ((if kIsH q then 1 else 0) + (if (fun _ => false) q then 0 else 0)) := by
  rcases q with x | mc | c
  · simp only [uH, OComp.Bounded, owIsP, kIsH]
    simp only [Bool.false_eq_true, if_false]
    intro r; split <;> trivial
  · simp [uH, OComp.Bounded, owIsP, kIsH]
  · cases e <;> simp [uH, OComp.Bounded, owIsP, kIsH]

lemma uH_costV [DecidableEq CT] (e : Bool) (h : M × CT → K) (d : CT → K) (cs : CT)
    (s : Option M) (q : KQ X (M × CT) CT) :
    (uH (Y := Y) e h d cs s q).Bounded owIsV
      ((if (e && kIsD q) then 1 else 0) + (if (fun _ => false) q then 0 else 0)) := by
  rcases q with x | mc | c
  · simp only [uH, OComp.Bounded, owIsV, kIsD]
    simp only [Bool.false_eq_true, if_false, Bool.and_false]
    intro r; split <;> trivial
  · simp [uH, OComp.Bounded, owIsV, kIsD]
  · cases e <;> simp [uH, OComp.Bounded, owIsV, kIsD]

lemma redU_bounded [DecidableEq M] [Fintype M] [Nonempty M] [DecidableEq CT] [Fintype CT]
    [Fintype K] [Nonempty K] (e : Bool) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (p : OWQ X M CT → Bool) (pin : KQ X (M × CT) CT → Bool) (n : ℕ)
    (hB : B.Bounded pin n)
    (hh : ∀ (h : M × CT → K) (d : CT → K) (cs : CT) (s : Option M) (q : KQ X (M × CT) CT),
      (uH (Y := Y) e h d cs s q).Bounded p
      ((if pin q then 1 else 0) + (if (fun _ => false) q then 0 else 0))) :
    (redU e B).Bounded p n := by
  intro w i
  have hs := OComp.bounded_sim (uH (Y := Y) e w.2.1 w.2.2.1 i.2) p pin (fun _ => false) 1 0
    (hh _ _ _) (B.comp w.1 (i.1, i.2, w.2.2.2.1)) n 0 (hB _ _) (OComp.bounded_false _ 0) none
  have := OComp.bounded_bind (b := 0) _ (fun pr : Bool × Option M =>
    (OComp.ret (pr.2.getD w.2.2.2.2) : OComp (OWQ X M CT) (OWR Y) M)) hs (fun _ => trivial)
  simp only [one_mul, mul_zero, add_zero] at this
  exact this

/-- Real-world coins vs. OW coins: the event `dec(c*) ≠ m*` has probability `failAvg`. -/
lemma prob_fail_W [DecidableEq X] [Fintype X] [Fintype Y] [Fintype KC] [Fintype RC]
    [Fintype M] [DecidableEq M] [Fintype CT] [DecidableEq CT] [Fintype K] [Nonempty K] (Ω : Type) [Fintype Ω]
    [Nonempty Ω] (F : (X → Y) → PKE KC RC PK SK M CT) :
    prob (fun w : Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K =>
      (F w.2.1).dec ((F w.2.1).keygen w.2.2.2.1).2
        ((F w.2.1).enc ((F w.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1.1 w.2.2.2.2.1.2) ≠
          some w.2.2.2.2.1.1) = failAvg F := by
  let e : (Ω × (M × CT → K) × K) × ((X → Y) × KC × M × RC) ≃
      Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K :=
    { toFun := fun x => (x.1.1, x.2.1, x.1.2.1, x.2.2.1, (x.2.2.2.1, x.2.2.2.2), x.1.2.2)
      invFun := fun w => ((w.1, w.2.2.1, w.2.2.2.2.2), (w.2.1, w.2.2.2.1, w.2.2.2.2.1.1,
        w.2.2.2.2.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := prob_equiv e (fun w : Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K =>
      (F w.2.1).dec ((F w.2.1).keygen w.2.2.2.1).2
        ((F w.2.1).enc ((F w.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1.1 w.2.2.2.2.1.2) ≠
          some w.2.2.2.2.1.1)
  rw [← h1]
  exact prob_marg_right (fun y : (X → Y) × KC × M × RC =>
    (F y.1).dec ((F y.1).keygen y.2.1).2 ((F y.1).enc ((F y.1).keygen y.2.1).1 y.2.2.1 y.2.2.2) ≠
      some y.2.2.1)

end U

end CityFO

-- ===== UPerpMain =====

namespace CityFO

open Classical

section U
variable {KC RC PK SK M CT K X Y : Type}

theorem Uperp_cca' [DecidableEq X] [Fintype X] [Fintype Y]
    [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT]
    [DecidableEq CT] [Fintype K] [Nonempty K] (F : (X → Y) → PKE KC RC PK SK M CT)
    (qG qH qD : ℕ) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) (hD : B.Bounded kIsD qD) :
    (redU true B).Bounded owIsG qG ∧ (redU true B).Bounded owIsP qH ∧
      (redU true B).Bounded owIsV qD ∧
      advCCA (Uperp F) B ≤ failAvg F + advOW F (redU true B) := by
  refine ⟨redU_bounded true B _ _ qG hG (fun h d cs s q => uH_costG true h d cs s q),
    redU_bounded true B _ _ qH hH (fun h d cs s q => uH_costP true h d cs s q),
    redU_bounded true B _ _ qD (by simpa using hD) (fun h d cs s q => uH_costV true h d cs s q),
    ?_⟩
  have hA := stepA (Uperp F) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun g h h' sk c hh => by simp only [Uperp]; congr 1; funext m; exact hh m) B
  let ok : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K → Prop := fun w : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K => (F w.2.1).dec ((F w.2.1).keygen w.2.2.2.1).2
        ((F w.2.1).enc ((F w.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1.1 w.2.2.2.2.1.2) =
          some w.2.2.2.2.1.1
  let Q1 : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K → Prop := fun w =>
      ∃ q ∈ (B.comp w.1 (((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1,
          ((Uperp F w.2.1 w.2.2.1).encap ((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1, w.2.2.2.2.2)).queries
        (kemO (Uperp F) w.2.1 w.2.2.1 ((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).2
          ((Uperp F w.2.1 w.2.2.1).encap ((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1),
        q = .inr (.inl (w.2.2.2.2.1.1,
          ((Uperp F w.2.1 w.2.2.1).encap ((Uperp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1))
  have hsplit : prob Q1 ≤ prob (fun w => Q1 w ∧ ok w) + prob (fun w => ¬ ok w) := by
    refine le_trans (prob_mono (F := fun w => (Q1 w ∧ ok w) ∨ ¬ ok w) ?_) (prob_or_le _ _)
    intro w hw; by_cases h : ok w
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr h
  have hB : prob (fun w => ¬ ok w) = failAvg F := by
    exact prob_fail_W B.Ω F
  have hC : prob (fun w => Q1 w ∧ ok w) ≤ advOW F (redU true B) := by
    let V := (redU true B).Ω × (X → Y) × KC × M × RC
    let uf : (X → Y) → KC → CT → Option M := fun g kc => (F g).dec ((F g).keygen kc).2
    let ψ : V ≃ (B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K) × ((CT → K) × M) :=
      { toFun := fun v =>
          ((v.1.1, v.2.1, (swapHD (uf v.2.1 v.2.2.1) (v.1.2.1, v.1.2.2.1)).1, v.2.2.1,
              (v.2.2.2.1, v.2.2.2.2), v.1.2.2.2.1),
            ((swapHD (uf v.2.1 v.2.2.1) (v.1.2.1, v.1.2.2.1)).2, v.1.2.2.2.2))
        invFun := fun x =>
          ((x.1.1, (swapHD (uf x.1.2.1 x.1.2.2.2.1) (x.1.2.2.1, x.2.1)).1,
              (swapHD (uf x.1.2.1 x.1.2.2.2.1) (x.1.2.2.1, x.2.1)).2, x.1.2.2.2.2.2, x.2.2),
            x.1.2.1, x.1.2.2.2.1, x.1.2.2.2.2.1.1, x.1.2.2.2.2.1.2)
        left_inv := fun v => by
          simp only [Prod.mk.eta, swapHD_invol]; try rfl
        right_inv := fun x => by
          simp only [Prod.mk.eta, swapHD_invol]; try rfl }
    have e1 := prob_marg_left (β := (CT → K) × M)
      (fun w : B.Ω × (X → Y) × (M × CT → K) × KC × (M × RC) × K => Q1 w ∧ ok w)
    have e2 := prob_equiv ψ (fun x => Q1 x.1 ∧ ok x.1)
    rw [← e1, ← e2]
    unfold advOW
    apply prob_mono
    intro v hv
    obtain ⟨⟨ω, h', d, k, m0⟩, g, kc, m, r⟩ := v
    obtain ⟨⟨q, hq, hqe⟩, hok⟩ := hv
    simp only [ψ, Equiv.coe_fn_mk] at hq hqe hok
    show owOut F (redU true B) ((ω, h', d, k, m0), g, kc, m, r) = m
    unfold owOut
    simp only
    rw [redU_out]
    have horacle : uAns true h' d ((F g).enc ((F g).keygen kc).1 m r)
        (owO F g ((F g).keygen kc).2 ((F g).enc ((F g).keygen kc).1 m r)) =
        kemO (Uperp F) g (swapHD (uf g kc) (h', d)).1 ((F g).keygen kc).2
          ((F g).enc ((F g).keygen kc).1 m r) := by
      funext q; exact (uperp_oracle F g h' d _ _ q).symm
    rw [horacle]
    have hq' : q ∈ (B.comp ω (((F g).keygen kc).1, (F g).enc ((F g).keygen kc).1 m r, k)).queries
        (kemO (Uperp F) g (swapHD (uf g kc) (h', d)).1 ((F g).keygen kc).2
          ((F g).enc ((F g).keygen kc).1 m r)) := hq
    have hqe' : q = .inr (.inl (m, (F g).enc ((F g).keygen kc).1 m r)) := hqe
    have hok' : (F g).dec ((F g).keygen kc).2 ((F g).enc ((F g).keygen kc).1 m r) = some m := hok
    clear hq hqe hok
    rw [findSome_eq _ _ q m hq']
    · rfl
    · subst hqe'
      simp only [uH, owO, OComp.eval_query, OComp.eval_ret, bitOf]
      simp [hok']
    · intro y m' hy
      rcases y with x | mc | c
      · simp only [uH, owO, OComp.eval_query] at hy; simp at hy
      · simp only [uH, owO, OComp.eval_query, OComp.eval_ret, bitOf] at hy
        by_cases h1 : (F g).dec ((F g).keygen kc).2 mc.2 = some mc.1
        · by_cases h2 : mc.2 = (F g).enc ((F g).keygen kc).1 m r
          · simp [h2] at hy
            rw [hok'] at hy
            rw [← hy.2]; exact (Option.some.inj hy.1).symm
          · simp [h2] at hy
        · simp [h1] at hy
      · simp [uH, owO] at hy
  have hA' : advCCA (Uperp F) B ≤ prob Q1 := hA
  linarith

end U

end CityFO

-- ===== UNp =====

namespace CityFO

open Classical

section U
variable {KC RC PK SK M CT K X Y : Type}

/-- First message coordinate of an `H`-query (junk otherwise). -/
noncomputable def hFst [Nonempty M] : KQ X (M × CT) CT → M
  | .inr (.inl mc) => mc.1
  | _ => Classical.arbitrary M

lemma unp_oracle [DecidableEq M] [DecidableEq CT] [Nonempty M]
    (F : (X → Y) → PKE KC RC PK SK M CT)
    (g : X → Y) (h : M × CT → K) (d : CT → K) (sk : SK) (s : M) (cs : CT)
    (q : KQ X (M × CT) CT) (hq : ¬ (kIsH q = true ∧ hFst q = s)) :
    uAns false h d cs (owO F g sk cs) q =
      kemO (Unp F) g (swapHD (fun c => some (((F g).dec sk c).getD s)) (h, d)).1 (sk, s) cs q := by
  unfold uAns
  rcases q with x | mc | c
  · rfl
  · simp only [kIsH, hFst, true_and] at hq
    simp only [kemO, uH, owO, OComp.eval_query, OComp.eval_ret, bitOf, swapHD]
    by_cases h1 : (F g).dec sk mc.2 = some mc.1
    · simp [h1]
    · have h2 : ¬ (((F g).dec sk mc.2).getD s = mc.1) := by
        intro e
        rcases hdd : (F g).dec sk mc.2 with _ | m
        · rw [hdd] at e; exact hq e.symm
        · rw [hdd] at e h1; simp at e; exact h1 (by rw [e])
      simp [h1, h2]
  · simp only [kemO, uH, Unp, OComp.eval_ret, swapHD, Bool.false_eq_true, if_false]
    by_cases hc : c = cs
    · simp [hc]
    · simp only [hc, if_false]
      rcases hu : (F g).dec sk c with _ | m
      · simp
      · simp

theorem Unotperp_cca' [DecidableEq X] [Fintype X] [Fintype Y]
    [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT]
    [DecidableEq CT] [Fintype K] [Nonempty K] (F : (X → Y) → PKE KC RC PK SK M CT)
    (qG qH : ℕ) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) :
    (redU false B).Bounded owIsG qG ∧ (redU false B).Bounded owIsP qH ∧
      (redU false B).Bounded owIsV 0 ∧
      advCCA (Unp F) B ≤ (qH : ℝ) / Fintype.card M + failAvg F + advOW F (redU false B) := by
  have hfalse : (fun q : KQ X (M × CT) CT => false && kIsD q) = fun _ => false := by
    funext q; simp
  refine ⟨redU_bounded false B _ _ qG hG (fun h d cs s q => uH_costG false h d cs s q),
    redU_bounded false B _ _ qH hH (fun h d cs s q => uH_costP false h d cs s q),
    redU_bounded false B _ _ 0 (by rw [hfalse]; intro ω i; exact OComp.bounded_false _ 0)
      (fun h d cs s q => uH_costV false h d cs s q), ?_⟩
  have hA := stepA (Unp F) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun g h h' sk c hh => by
      simp only [Unp]; congr 1; split <;> exact hh _) B
  let ok : B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K → Prop := fun w =>
    (F w.2.1).dec ((F w.2.1).keygen w.2.2.2.1.1).2
        ((F w.2.1).enc ((F w.2.1).keygen w.2.2.2.1.1).1 w.2.2.2.2.1.1 w.2.2.2.2.1.2) =
          some w.2.2.2.2.1.1
  let Q1 : B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K → Prop := fun w =>
      ∃ q ∈ (B.comp w.1 (((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1,
          ((Unp F w.2.1 w.2.2.1).encap ((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1, w.2.2.2.2.2)).queries
        (kemO (Unp F) w.2.1 w.2.2.1 ((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).2
          ((Unp F w.2.1 w.2.2.1).encap ((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1),
        q = .inr (.inl (w.2.2.2.2.1.1,
          ((Unp F w.2.1 w.2.2.1).encap ((Unp F w.2.1 w.2.2.1).keygen w.2.2.2.1).1
            w.2.2.2.2.1).1))
  have hA' : advCCA (Unp F) B ≤ prob Q1 := hA
  have hsplit : prob Q1 ≤ prob (fun w => Q1 w ∧ ok w) + prob (fun w => ¬ ok w) := by
    refine le_trans (prob_mono (F := fun w => (Q1 w ∧ ok w) ∨ ¬ ok w) ?_) (prob_or_le _ _)
    intro w hw; by_cases h : ok w
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr h
  have hB : prob (fun w => ¬ ok w) = failAvg F := by
    have h0 := prob_fail_W (B.Ω × M) F (K := K)
    let e : B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K ≃
        (B.Ω × M) × (X → Y) × (M × CT → K) × KC × (M × RC) × K :=
      { toFun := fun w => ((w.1, w.2.2.2.1.2), w.2.1, w.2.2.1, w.2.2.2.1.1, w.2.2.2.2.1,
          w.2.2.2.2.2)
        invFun := fun x => (x.1.1, x.2.1, x.2.2.1, (x.2.2.2.1, x.1.2), x.2.2.2.2.1, x.2.2.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← h0, ← prob_equiv e]
    rfl
  have hC : prob (fun w => Q1 w ∧ ok w) ≤
      advOW F (redU false B) + (qH : ℝ) / Fintype.card M := by
    let uf : (X → Y) → KC → M → CT → Option M := fun g kc s c =>
      some (((F g).dec ((F g).keygen kc).2 c).getD s)
    let ψ : ((redU false B).Ω × (X → Y) × KC × M × RC) × M ≃
        (B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K) × ((CT → K) × M) :=
      { toFun := fun y =>
          ((y.1.1.1, y.1.2.1, (swapHD (uf y.1.2.1 y.1.2.2.1 y.2) (y.1.1.2.1, y.1.1.2.2.1)).1,
              (y.1.2.2.1, y.2), (y.1.2.2.2.1, y.1.2.2.2.2), y.1.1.2.2.2.1),
            ((swapHD (uf y.1.2.1 y.1.2.2.1 y.2) (y.1.1.2.1, y.1.1.2.2.1)).2, y.1.1.2.2.2.2))
        invFun := fun x =>
          (((x.1.1, (swapHD (uf x.1.2.1 x.1.2.2.2.1.1 x.1.2.2.2.1.2) (x.1.2.2.1, x.2.1)).1,
              (swapHD (uf x.1.2.1 x.1.2.2.2.1.1 x.1.2.2.2.1.2) (x.1.2.2.1, x.2.1)).2,
              x.1.2.2.2.2.2, x.2.2),
            x.1.2.1, x.1.2.2.2.1.1, x.1.2.2.2.2.1.1, x.1.2.2.2.2.1.2), x.1.2.2.2.1.2)
        left_inv := fun v => by
          simp only [Prod.mk.eta, swapHD_invol]; try rfl
        right_inv := fun x => by
          simp only [Prod.mk.eta, swapHD_invol]; try rfl }
    have e1 := prob_marg_left (β := (CT → K) × M)
      (fun w : B.Ω × (X → Y) × (M × CT → K) × (KC × M) × (M × RC) × K => Q1 w ∧ ok w)
    have e2 := prob_equiv ψ (fun x => Q1 x.1 ∧ ok x.1)
    rw [← e1, ← e2]
    let win : (redU false B).Ω × (X → Y) × KC × M × RC → Prop := fun v =>
      owOut F (redU false B) v = v.2.2.2.1
    let Bad : ((redU false B).Ω × (X → Y) × KC × M × RC) × M → Prop := fun y =>
      ∃ q ∈ (B.comp y.1.1.1 (((F y.1.2.1).keygen y.1.2.2.1).1,
          (F y.1.2.1).enc ((F y.1.2.1).keygen y.1.2.2.1).1 y.1.2.2.2.1 y.1.2.2.2.2,
          y.1.1.2.2.2.1)).queries
        (uAns false y.1.1.2.1 y.1.1.2.2.1
          ((F y.1.2.1).enc ((F y.1.2.1).keygen y.1.2.2.1).1 y.1.2.2.2.1 y.1.2.2.2.2)
          (owO F y.1.2.1 ((F y.1.2.1).keygen y.1.2.2.1).2
            ((F y.1.2.1).enc ((F y.1.2.1).keygen y.1.2.2.1).1 y.1.2.2.2.1 y.1.2.2.2.2))),
        kIsH q = true ∧ hFst q = y.2
    have hwin : prob (fun y : ((redU false B).Ω × (X → Y) × KC × M × RC) × M => win y.1) =
        advOW F (redU false B) := prob_marg_left win
    have hbad : prob Bad ≤ (qH : ℝ) / Fintype.card M := by
      let Wr := (M × CT → K) × (CT → K) × K × M × (X → Y) × KC × M × RC
      let e : B.Ω × Wr × M ≃ ((redU false B).Ω × (X → Y) × KC × M × RC) × M :=
        { toFun := fun x => (((x.1, x.2.1.1, x.2.1.2.1, x.2.1.2.2.1, x.2.1.2.2.2.1),
            x.2.1.2.2.2.2.1, x.2.1.2.2.2.2.2.1, x.2.1.2.2.2.2.2.2.1, x.2.1.2.2.2.2.2.2.2), x.2.2)
          invFun := fun y => (y.1.1.1, (y.1.1.2.1, y.1.1.2.2.1, y.1.1.2.2.2.1, y.1.1.2.2.2.2,
            y.1.2.1, y.1.2.2.1, y.1.2.2.2.1, y.1.2.2.2.2), y.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← prob_equiv e]
      exact guess_gen B
        (fun wr : Wr => (((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).1,
          (F wr.2.2.2.2.1).enc ((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).1 wr.2.2.2.2.2.2.1
            wr.2.2.2.2.2.2.2, wr.2.2.1))
        (fun wr : Wr => uAns false wr.1 wr.2.1
          ((F wr.2.2.2.2.1).enc ((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).1 wr.2.2.2.2.2.2.1
            wr.2.2.2.2.2.2.2)
          (owO F wr.2.2.2.2.1 ((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).2
            ((F wr.2.2.2.2.1).enc ((F wr.2.2.2.2.1).keygen wr.2.2.2.2.2.1).1 wr.2.2.2.2.2.2.1
              wr.2.2.2.2.2.2.2)))
        hFst kIsH qH hH
    have hpt : ∀ y, (Q1 (ψ y).1 ∧ ok (ψ y).1) → win y.1 ∨ Bad y := by
      rintro ⟨⟨⟨ω, h', d, k, m0⟩, g, kc, m, r⟩, s⟩ ⟨⟨q, hq, hqe⟩, hok⟩
      by_cases hb : Bad ((⟨ω, h', d, k, m0⟩, g, kc, m, r), s)
      · exact Or.inr hb
      left
      simp only [ψ, Equiv.coe_fn_mk] at hq hqe hok
      have hq' : q ∈ (B.comp ω (((F g).keygen kc).1, (F g).enc ((F g).keygen kc).1 m r, k)).queries
          (kemO (Unp F) g (swapHD (uf g kc s) (h', d)).1 (((F g).keygen kc).2, s)
            ((F g).enc ((F g).keygen kc).1 m r)) := hq
      have hqe' : q = .inr (.inl (m, (F g).enc ((F g).keygen kc).1 m r)) := hqe
      have hok' : (F g).dec ((F g).keygen kc).2 ((F g).enc ((F g).keygen kc).1 m r) = some m := hok
      clear hq hqe hok
      have hcong := OComp.eval_congr_noBad
        (uAns false h' d ((F g).enc ((F g).keygen kc).1 m r)
          (owO F g ((F g).keygen kc).2 ((F g).enc ((F g).keygen kc).1 m r)))
        (kemO (Unp F) g (swapHD (uf g kc s) (h', d)).1 (((F g).keygen kc).2, s)
            ((F g).enc ((F g).keygen kc).1 m r))
        (fun q => kIsH q = true ∧ hFst q = s)
        (fun q hq => unp_oracle F g h' d _ s _ q hq)
        (B.comp ω (((F g).keygen kc).1, (F g).enc ((F g).keygen kc).1 m r, k))
        (fun q hq hb' => hb ⟨q, hq, hb'⟩)
      rw [← hcong.2] at hq'
      show owOut F (redU false B) ((ω, h', d, k, m0), g, kc, m, r) = m
      unfold owOut
      simp only
      rw [redU_out]
      rw [findSome_eq _ _ q m hq']
      · rfl
      · subst hqe'
        simp only [uH, owO, OComp.eval_query, OComp.eval_ret, bitOf]
        simp [hok']
      · intro y m' hy
        rcases y with x | mc | c
        · simp only [uH, owO, OComp.eval_query] at hy; simp at hy
        · simp only [uH, owO, OComp.eval_query, OComp.eval_ret, bitOf] at hy
          by_cases h2 : mc.2 = (F g).enc ((F g).keygen kc).1 m r
          · simp [h2] at hy
            rw [hok'] at hy
            rw [← hy.2]; exact (Option.some.inj hy.1).symm
          · simp [h2] at hy
        · simp [uH, owO] at hy
    calc prob (fun y => Q1 (ψ y).1 ∧ ok (ψ y).1)
        ≤ prob (fun y : ((redU false B).Ω × (X → Y) × KC × M × RC) × M => win y.1 ∨ Bad y) :=
          prob_mono hpt
      _ ≤ _ := prob_or_le _ _
      _ ≤ _ := by rw [hwin]; linarith
  linarith

end U

end CityFO

open CityFO in
theorem solution {KC RC PK SK M CT K X Y : Type} [DecidableEq X] [Fintype X] [Fintype Y]
    [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M] [Nonempty M] [Fintype CT]
    [DecidableEq CT] [Fintype K] [Nonempty K] (F : (X → Y) → PKE KC RC PK SK M CT)
    (qG qH : ℕ) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool)
    (hG : B.Bounded kIsG qG) (hH : B.Bounded kIsH qH) :
    (redU false B).Bounded owIsG qG ∧ (redU false B).Bounded owIsP qH ∧
      (redU false B).Bounded owIsV 0 ∧
      advCCA (Unp F) B ≤ (qH : ℝ) / Fintype.card M + failAvg F + advOW F (redU false B) := by
  apply CityFO.Unotperp_cca' <;> assumption
