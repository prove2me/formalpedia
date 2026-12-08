-- Prove2me | solution 1 for CityBCS.fischlin_extract
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:40:53.636045+00:00
-- url     : https://prove2.me/submissions/a23a6362-6fc8-4585-91f2-41cd2bf44e3c

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

-- ===== Core =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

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
lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by rw [propext h]

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (∑ ω, ind (E ω)) / Fintype.card Ω := by
  unfold prob ind
  congr 1
  rw [Finset.sum_boole]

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

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω' → Prop) :
    prob (fun ω => F (e ω)) = prob F := by
  rw [prob_eq_sum, prob_eq_sum, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e (fun ω' => ind (F ω'))

lemma prob_false {Ω : Type*} [Fintype Ω] : prob (fun _ : Ω => False) = 0 := by
  rw [prob_eq_sum]; simp [ind]

lemma prob_empty {Ω : Type*} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  rw [prob_eq_sum]; simp

/-- Probability over a product as the average of the fibre probabilities. -/
lemma prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ a, prob (fun b => E (a, b))) / Fintype.card α := by
  simp only [prob_eq_sum, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, mul_comm]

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

lemma prob_le_card {R : Type*} [Fintype R] (P : R → Prop) (s : Finset R)
    (h : ∀ v, P v → v ∈ s) : prob P ≤ (s.card : ℝ) / Fintype.card R := by
  rw [prob_eq_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc (∑ v : R, ind (P v)) ≤ ∑ v : R, ind (v ∈ s) :=
        Finset.sum_le_sum fun v _ => ind_mono (h v)
    _ = s.card := by
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · rw [Finset.sum_congr rfl (fun v hv => ind_of hv)]; simp
        · intro v _ hv; exact ind_of_not hv

/-! ## Splitting a dependent uniform function at one coordinate -/

section Split
variable {I : Type} [Fintype I] [DecidableEq I] {β : I → Type} [∀ i, Fintype (β i)]
  [∀ i, DecidableEq (β i)]

lemma sum_split_dep (i : I) (g : ((j : I) → β j) → ℝ)
    (hg : ∀ f w, g (Function.update f i w) = g f) (v : β i) :
    ∑ f : ((j : I) → β j), ind (f i = v) * g f =
      (∑ f : ((j : I) → β j), g f) / Fintype.card (β i) := by
  have key : ∀ v', ∑ f : ((j : I) → β j), ind (f i = v') * g f =
      ∑ f : ((j : I) → β j), ind (f i = v) * g f := by
    intro v'
    let φ : ((j : I) → β j) ≃ ((j : I) → β j) :=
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
  have hsum : ∑ f : ((j : I) → β j), g f =
      ∑ v' : β i, ∑ f : ((j : I) → β j), ind (f i = v') * g f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Finset.sum_mul]
    have : ∑ v' : β i, ind (f i = v') = 1 := by
      rw [Finset.sum_eq_single (f i)]
      · exact ind_of rfl
      · intro b _ hb; exact ind_of_not (Ne.symm hb)
      · simp
    rw [this, one_mul]
  rw [hsum]
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (β i) : ℝ) ≠ 0 := by
    have : Nonempty (β i) := ⟨v⟩
    exact_mod_cast (Fintype.card_ne_zero (α := β i))
  field_simp

/-- `∑_f G f (f i) = ∑_v (∑_f G f v) / |β i|` when `G · v` ignores coordinate `i`. -/
lemma sum_split_eval (i : I) (G : ((j : I) → β j) → β i → ℝ)
    (hG : ∀ f w v, G (Function.update f i w) v = G f v) :
    ∑ f : ((j : I) → β j), G f (f i) =
      ∑ v : β i, (∑ f : ((j : I) → β j), G f v) / Fintype.card (β i) := by
  have h1 : ∀ f : ((j : I) → β j), G f (f i) = ∑ v : β i, ind (f i = v) * G f v := by
    intro f
    rw [Finset.sum_eq_single (f i)]
    · simp [ind_of]
    · intro b _ hb; rw [ind_of_not (Ne.symm hb), zero_mul]
    · simp
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  exact sum_split_dep i (fun f => G f v) (fun f w => hG f w v) v

end Split

/-! ## Oracle computations: bind, bounds, table runs -/

namespace OComp

variable {Q R α β : Type}

/-- Monadic bind. -/
def bind' : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query x k, f => .query x (fun r => bind' (k r) f)

lemma eval_bind' (H : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind' f).eval H = (f (c.eval H)).eval H := by
  induction c with
  | ret a => rfl
  | query x k ih => simp only [bind', eval]; exact ih _

lemma trace_bind' (H : Q → R) (c : OComp Q R α) (f : α → OComp Q R β) :
    (c.bind' f).trace H = c.trace H ++ (f (c.eval H)).trace H := by
  induction c with
  | ret a => simp [bind', trace, eval]
  | query x k ih => simp only [bind', trace, eval, ih, List.cons_append]

lemma numQ_mono (p : Q → Bool) (c : OComp Q R α) :
    ∀ n n', c.NumQ p n → n ≤ n' → c.NumQ p n' := by
  induction c with
  | ret a => intros; trivial
  | query x k ih =>
    intro n n' h hle
    simp only [NumQ] at h ⊢
    split_ifs at h ⊢ with hp
    · exact ⟨by omega, fun r => ih r _ _ (h.2 r) (by omega)⟩
    · exact fun r => ih r _ _ (h r) hle

lemma numQ_bind' (p : Q → Bool) (c : OComp Q R α) (f : α → OComp Q R β) (m : ℕ)
    (hf : ∀ a, (f a).NumQ p m) : ∀ n, c.NumQ p n → (c.bind' f).NumQ p (n + m) := by
  induction c with
  | ret a => intro n _; exact numQ_mono p (f a) m (n + m) (hf a) (by omega)
  | query x k ih =>
    intro n h
    simp only [NumQ, bind'] at h ⊢
    split_ifs at h ⊢ with hp
    · refine ⟨by omega, fun r => ?_⟩
      have := ih r (n - 1) (h.2 r)
      have e : n - 1 + m = n + m - 1 := by omega
      rw [← e]; exact this
    · exact fun r => ih r n (h r)

lemma numQ_of_bounded (p : Q → Bool) (c : OComp Q R α) :
    ∀ n, c.Bounded n → c.NumQ p n := by
  induction c with
  | ret a => intros; trivial
  | query x k ih =>
    intro n h
    simp only [Bounded, NumQ, if_true] at h
    simp only [NumQ]
    split_ifs
    · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
    · exact fun r => numQ_mono p _ (n - 1) n (ih r _ (h.2 r)) (by omega)

lemma bounded_bind' (c : OComp Q R α) (f : α → OComp Q R β) (n m : ℕ)
    (hc : c.Bounded n) (hf : ∀ a, (f a).Bounded m) : (c.bind' f).Bounded (n + m) :=
  numQ_bind' _ c f m hf n hc

lemma bounded_query (x : Q) (k : R → OComp Q R α) (n : ℕ) :
    (OComp.query x k).Bounded n ↔ 0 < n ∧ ∀ r, (k r).Bounded (n - 1) := by
  simp [OComp.Bounded, OComp.NumQ]

lemma bounded_ret (a : α) (n : ℕ) : (OComp.ret a : OComp Q R α).Bounded n := trivial

end OComp

section Tab

variable {D A α : Type} [DecidableEq D]

/-- Table run: known points are answered from the table, fresh points are appended. -/
def wtab (O : D → A) : OComp D A α → List (D × A) → List (D × A)
  | .ret _, L => L
  | .query x k, L =>
    match L.lookup x with
    | some v => wtab O (k v) L
    | none => wtab O (k (O x)) (L ++ [(x, O x)])

/-- Table consistent with the oracle. -/
def Cons (O : D → A) (L : List (D × A)) : Prop := ∀ p ∈ L, O p.1 = p.2

lemma mem_of_lookup {L : List (D × A)} {x : D} {v : A} (h : L.lookup x = some v) :
    (x, v) ∈ L := by
  induction L with
  | nil => simp at h
  | cons p L ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup] at h
    by_cases hx : x = a
    · subst hx; simp at h; subst h; simp
    · have hb : (x == a) = false := beq_eq_false_iff_ne.mpr hx
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (ih h)

lemma cons_lookup {O : D → A} {L : List (D × A)} (hL : Cons O L) {x : D} {v : A}
    (h : L.lookup x = some v) : v = O x := (hL _ (mem_of_lookup h)).symm

lemma cons_append {O : D → A} {L : List (D × A)} (hL : Cons O L) (x : D) :
    Cons O (L ++ [(x, O x)]) := by
  intro p hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with hp | rfl
  · exact hL p hp
  · rfl

lemma wtab_cons (O : D → A) (c : OComp D A α) :
    ∀ L, Cons O L → Cons O (wtab O c L) := by
  induction c with
  | ret a => intro L h; exact h
  | query x k ih =>
    intro L hL
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L hL
    | none => exact ih _ _ (cons_append hL x)

lemma wtab_prefix (O : D → A) (c : OComp D A α) :
    ∀ L, ∃ L', wtab O c L = L ++ L' := by
  induction c with
  | ret a => intro L; exact ⟨[], by simp [wtab]⟩
  | query x k ih =>
    intro L
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L
    | none =>
      obtain ⟨L', hL'⟩ := ih (O x) (L ++ [(x, O x)])
      exact ⟨(x, O x) :: L', by simp [hL']⟩

lemma wtab_bind' (O : D → A) {β : Type} (c : OComp D A α) (f : α → OComp D A β) :
    ∀ L, Cons O L → wtab O (c.bind' f) L = wtab O (f (c.eval O)) (wtab O c L) := by
  induction c with
  | ret a => intro L _; rfl
  | query x k ih =>
    intro L hL
    simp only [OComp.bind', wtab, OComp.eval]
    cases h : L.lookup x with
    | some v =>
      have := cons_lookup hL h; subst this
      exact ih _ L hL
    | none => exact ih _ _ (cons_append hL x)

lemma lookup_isSome_of_mem {L : List (D × A)} {x : D} (h : x ∈ L.map Prod.fst) :
    (L.lookup x).isSome := by
  rw [List.lookup_isSome_iff]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact ⟨p, hp, by simp⟩

lemma pair_mem_of_cons {O : D → A} {L : List (D × A)} (hL : Cons O L) {x : D}
    (h : x ∈ L.map Prod.fst) : (x, O x) ∈ L := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  have := hL p hp
  rw [this]; exact hp

/-- Every traced point is in the final table. -/
lemma trace_sub_wtab (O : D → A) (c : OComp D A α) :
    ∀ L, Cons O L → ∀ p ∈ c.trace O, p ∈ wtab O c L := by
  induction c with
  | ret a => intro L _ p hp; simp [OComp.trace] at hp
  | query x k ih =>
    intro L hL p hp
    simp only [OComp.trace, List.mem_cons] at hp
    simp only [wtab]
    cases h : L.lookup x with
    | some v =>
      have hv := cons_lookup hL h; subst hv
      rcases hp with rfl | hp
      · obtain ⟨L', hL'⟩ := wtab_prefix O (k (O x)) L
        simp only; rw [hL']; exact List.mem_append_left _ (mem_of_lookup h)
      · exact ih _ L hL p hp
    | none =>
      simp only
      rcases hp with rfl | hp
      · obtain ⟨L', hL'⟩ := wtab_prefix O (k (O x)) (L ++ [(x, O x)])
        rw [hL']; simp
      · exact ih _ _ (cons_append hL x) p hp

/-- Entries of the final table are old entries or traced points. -/
lemma wtab_keys (O : D → A) (c : OComp D A α) :
    ∀ L, Cons O L → ∀ p ∈ wtab O c L, p ∈ L ∨ p ∈ c.trace O := by
  induction c with
  | ret a => intro L _ p hp; exact Or.inl hp
  | query x k ih =>
    intro L hL p hp
    simp only [wtab] at hp
    simp only [OComp.trace, List.mem_cons]
    cases h : L.lookup x with
    | some v =>
      rw [h] at hp
      have hv := cons_lookup hL h; subst hv
      rcases ih _ L hL p hp with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
    | none =>
      rw [h] at hp
      rcases ih _ _ (cons_append hL x) p hp with h1 | h1
      · simp only [List.mem_append, List.mem_singleton] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)

lemma wtab_length (O : D → A) (c : OComp D A α) :
    ∀ n L, c.Bounded n → (wtab O c L).length ≤ L.length + n := by
  induction c with
  | ret a => intro n L _; simp [wtab]
  | query x k ih =>
    intro n L hb
    rw [OComp.bounded_query] at hb
    simp only [wtab]
    cases h : L.lookup x with
    | some v => have := ih v (n - 1) L (hb.2 v); simp only; omega
    | none =>
      have := ih (O x) (n - 1) (L ++ [(x, O x)]) (hb.2 _); simp at this; simp only; omega

/-- Keys of a table stay without duplicates. -/
lemma wtab_nodup (O : D → A) (c : OComp D A α) :
    ∀ L, (L.map Prod.fst).Nodup → ((wtab O c L).map Prod.fst).Nodup := by
  induction c with
  | ret a => intro L h; exact h
  | query x k ih =>
    intro L hL
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L hL
    | none =>
      apply ih
      rw [List.lookup_eq_none_iff] at h
      simp only [List.map_append, List.map_cons, List.map_nil]
      apply List.Nodup.append hL (List.nodup_singleton _)
      simp only [List.disjoint_singleton]
      intro hm
      obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
      have := h p hp; simp [hpx] at this

lemma wtab_update {O O' : D → A} (x : D) (hO : ∀ z, z ≠ x → O z = O' z) (c : OComp D A α) :
    ∀ L, (L.lookup x).isSome → wtab O c L = wtab O' c L := by
  induction c with
  | ret a => intros; rfl
  | query z k ih =>
    intro L hx
    simp only [wtab]
    cases h : L.lookup z with
    | some v => exact ih v L hx
    | none =>
      have hz : z ≠ x := by
        intro e; subst e; rw [h] at hx; simp at hx
      simp only [hO z hz]
      apply ih
      rw [List.lookup_append]; cases hh : L.lookup x <;> simp_all

end Tab

end CityBCS

-- ===== Exp =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

section Exp

variable {D A α : Type} [DecidableEq D] [Fintype D] {β : D → Type} [∀ x, Fintype (β x)]
  [∀ x, DecidableEq (β x)]

/-- The oracle induced by a dependent function and an embedding of answers. -/
def embO (emb : (x : D) → β x → A) (H : (x : D) → β x) : D → A := fun x => emb x (H x)

lemma card_pi_ne_zero (hne : ∀ x, Nonempty (β x)) :
    (Fintype.card ((x : D) → β x) : ℝ) ≠ 0 := by
  have : Nonempty ((x : D) → β x) := ⟨fun x => Classical.choice (hne x)⟩
  exact_mod_cast Fintype.card_ne_zero

/-- **Potential-function (lazy sampling) lemma.** If the potential `Ψ` of the table does not
increase in expectation when a fresh point gets a uniform answer, then its expectation after
any table run is at most its initial value. -/
lemma exp_wtab (emb : (x : D) → β x → A) (Ψ : List (D × A) → ℝ) (hne : ∀ x, Nonempty (β x))
    (hΨ : ∀ L x, L.lookup x = none →
      (∑ v : β x, Ψ (L ++ [(x, emb x v)])) / Fintype.card (β x) ≤ Ψ L)
    (c : OComp D A α) : ∀ L,
      (∑ H : ((x : D) → β x), Ψ (wtab (embO emb H) c L)) / Fintype.card ((x : D) → β x)
        ≤ Ψ L := by
  have hc := card_pi_ne_zero (D := D) (β := β) hne
  induction c with
  | ret a =>
    intro L
    simp only [wtab, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp; rfl
  | query x k ih =>
    intro L
    simp only [wtab]
    cases h : L.lookup x with
    | some v => exact ih v L
    | none =>
      simp only
      let G : ((y : D) → β y) → β x → ℝ := fun H v =>
        Ψ (wtab (embO emb H) (k (emb x v)) (L ++ [(x, emb x v)]))
      have hG : ∀ H w v, G (Function.update H x w) v = G H v := by
        intro H w v
        simp only [G]
        congr 1
        apply wtab_update x
        · intro z hz; simp [embO, Function.update_of_ne hz]
        · rw [List.lookup_append]; cases L.lookup x <;> simp
      have e : ∀ H : ((y : D) → β y), Ψ (wtab (embO emb H) (k (embO emb H x))
          (L ++ [(x, embO emb H x)])) = G H (H x) := fun H => rfl
      simp only [e]
      rw [sum_split_eval x G hG, Finset.sum_div]
      refine le_trans ?_ (hΨ L x h)
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro v _
      rw [div_div, mul_comm, ← div_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact ih _ _

/-- Bad event along a table: some entry is bad relative to the entries before it. -/
def badAux (B : List (D × A) → D → A → Prop) : List (D × A) → List (D × A) → Prop
  | _, [] => False
  | acc, p :: rest => B acc p.1 p.2 ∨ badAux B (acc ++ [p]) rest

/-- Accumulated cost along a table. -/
noncomputable def costAux (δ : List (D × A) → D → ℝ) : List (D × A) → List (D × A) → ℝ
  | _, [] => 0
  | acc, p :: rest => δ acc p.1 + costAux δ (acc ++ [p]) rest

lemma badAux_append (B : List (D × A) → D → A → Prop) (L : List (D × A)) :
    ∀ acc p, badAux B acc (L ++ [p]) ↔ badAux B acc L ∨ B (acc ++ L) p.1 p.2 := by
  induction L with
  | nil => intro acc p; simp [badAux]
  | cons q L ih =>
    intro acc p
    simp only [List.cons_append, badAux, ih, List.append_assoc, List.singleton_append]
    tauto

lemma costAux_append (δ : List (D × A) → D → ℝ) (L : List (D × A)) :
    ∀ acc p, costAux δ acc (L ++ [p]) = costAux δ acc L + δ (acc ++ L) p.1 := by
  induction L with
  | nil => intro acc p; simp [costAux]
  | cons q L ih =>
    intro acc p
    simp only [List.cons_append, costAux, ih, List.append_assoc, List.singleton_append,
      List.nil_append]
    ring

lemma not_badAux (B : List (D × A) → D → A → Prop) (L : List (D × A)) :
    ∀ acc, ¬ badAux B acc L → ∀ L₁ p L₂, L = L₁ ++ p :: L₂ → ¬ B (acc ++ L₁) p.1 p.2 := by
  induction L with
  | nil => intro acc _ L₁ p L₂ h; simp at h
  | cons q L ih =>
    intro acc hb L₁ p L₂ h
    simp only [badAux, not_or] at hb
    cases L₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simpa using hb.1
    | cons q' L₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have := ih (acc ++ [q]) hb.2 L₁ p L₂ h
      simpa using this

lemma costAux_len (g : ℕ → ℝ) (L : List (D × A)) :
    ∀ acc, costAux (fun L _ => g L.length) acc L =
      ∑ j ∈ Finset.range L.length, g (acc.length + j) := by
  induction L with
  | nil => intro; simp [costAux]
  | cons q L ih =>
    intro acc
    simp only [costAux, ih, List.length_append, List.length_cons, List.length_nil]
    rw [Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro j _; congr 1; omega

lemma costAux_key (g : D → ℝ) (L : List (D × A)) :
    ∀ acc, costAux (fun _ x => g x) acc L = (L.map (fun p => g p.1)).sum := by
  induction L with
  | nil => intro; simp [costAux]
  | cons q L ih => intro acc; simp [costAux, ih]

/-- **Bad-event bound.** If a fresh point's uniform answer is bad with probability at most
`δ L x`, the probability that the table run contains a bad entry is at most the expected
accumulated cost. -/
lemma bad_bound (emb : (x : D) → β x → A) (B : List (D × A) → D → A → Prop)
    (δ : List (D × A) → D → ℝ) (hne : ∀ x, Nonempty (β x))
    (hB : ∀ L x, L.lookup x = none → prob (fun v : β x => B L x (emb x v)) ≤ δ L x)
    (c : OComp D A α) :
    prob (fun H : ((x : D) → β x) => badAux B [] (wtab (embO emb H) c [])) ≤
      (∑ H : ((x : D) → β x), costAux δ [] (wtab (embO emb H) c [])) /
        Fintype.card ((x : D) → β x) := by
  let Ψ : List (D × A) → ℝ := fun L => ind (badAux B [] L) - costAux δ [] L
  have hΨ : ∀ L x, L.lookup x = none →
      (∑ v : β x, Ψ (L ++ [(x, emb x v)])) / Fintype.card (β x) ≤ Ψ L := by
    intro L x hx
    have hcx : (Fintype.card (β x) : ℝ) ≠ 0 := by
      have := hne x; exact_mod_cast Fintype.card_ne_zero
    have hpos : (0 : ℝ) < Fintype.card (β x) := by
      have := hne x; exact_mod_cast Fintype.card_pos
    have h1 : ∀ v : β x, Ψ (L ++ [(x, emb x v)]) ≤
        ind (badAux B [] L) + ind (B L x (emb x v)) - costAux δ [] L - δ L x := by
      intro v
      simp only [Ψ, costAux_append, badAux_append, List.nil_append]
      have := ind_or_le (badAux B [] L) (B L x (emb x v))
      linarith
    have h2 := hB L x hx
    rw [prob_eq_sum] at h2
    rw [div_le_iff₀ hpos]
    calc (∑ v : β x, Ψ (L ++ [(x, emb x v)]))
        ≤ ∑ v : β x, (ind (badAux B [] L) + ind (B L x (emb x v)) - costAux δ [] L - δ L x) :=
          Finset.sum_le_sum fun v _ => h1 v
      _ = (ind (badAux B [] L) - costAux δ [] L - δ L x) * Fintype.card (β x) +
            ∑ v : β x, ind (B L x (emb x v)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (ind (badAux B [] L) - costAux δ [] L - δ L x) * Fintype.card (β x) +
            δ L x * Fintype.card (β x) := by
          have := (div_le_iff₀ hpos).mp h2; linarith
      _ = Ψ L * Fintype.card (β x) := by simp only [Ψ]; ring
  have key := exp_wtab emb Ψ hne hΨ c []
  have hc := card_pi_ne_zero (D := D) (β := β) hne
  have hcpos : (0 : ℝ) < Fintype.card ((x : D) → β x) := by
    have : Nonempty ((x : D) → β x) := ⟨fun x => Classical.choice (hne x)⟩
    exact_mod_cast Fintype.card_pos
  simp only [Ψ, badAux, costAux, ind_of_not not_false, sub_zero] at key
  rw [prob_eq_sum]
  simp only [Finset.sum_sub_distrib, sub_div] at key
  linarith

end Exp

end CityBCS

-- ===== FS =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

/-- Query a list of points in order. -/
def qAll {Q A : Type} : List Q → OComp Q A Unit
  | [] => .ret ()
  | z :: zs => .query z (fun _ => qAll zs)

lemma trace_qAll {Q A : Type} (O : Q → A) :
    ∀ l : List Q, (qAll l).trace O = l.map (fun z => (z, O z)) := by
  intro l; induction l with
  | nil => rfl
  | cons z l ih => simp [qAll, OComp.trace, ih]

lemma bounded_qAll {Q A : Type} : ∀ l : List Q, (qAll (A := A) l).Bounded l.length := by
  intro l; induction l with
  | nil => trivial
  | cons z l ih =>
    simp only [qAll]; rw [OComp.bounded_query]; exact ⟨by simp, fun _ => by simpa using ih⟩

lemma numQ_qAll {Q A : Type} (p : Q → Bool) :
    ∀ l : List Q, (qAll (A := A) l).NumQ p (l.filter p).length := by
  intro l; induction l with
  | nil => trivial
  | cons z l ih =>
    simp only [qAll, OComp.NumQ, List.filter_cons]
    split_ifs with hz
    · exact ⟨by simp, fun _ => by simpa using ih⟩
    · exact fun _ => ih

/-- Entries of a bad-free table avoid a table-independent bad predicate. -/
lemma not_bad_mem {D A : Type} [DecidableEq D] [Fintype D] (B : D → A → Prop) (L : List (D × A))
    (h : ¬ badAux (fun _ x v => B x v) [] L) : ∀ e ∈ L, ¬ B e.1 e.2 := by
  intro e he
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp he
  exact not_badAux _ _ [] h s e t rfl

lemma costAux_const {D A : Type} [DecidableEq D] [Fintype D] (ε : ℝ) (L : List (D × A)) :
    costAux (fun _ _ => ε) [] L = L.length * ε := by
  rw [costAux_key (fun _ => ε)]
  simp [List.sum_replicate]

theorem fs_rbr_proof {X M Ch : Type} [Fintype X] [Fintype M] [Fintype Ch] [DecidableEq X]
    [DecidableEq M] [DecidableEq Ch] {k : ℕ} (P : PCIP X k M Ch)
    (doom : X → (n : ℕ) → (Fin n → M × Ch) → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hP : P.RBRSound doom ε) (q : ℕ)
    (A : OAdv Unit (FSQ X M Ch k) Ch (X × (Fin k → M × Ch) × M)) (hA : A.Bounded q) :
    advFS P A ≤ ((q : ℝ) + k) * ε := by
  obtain ⟨h1, h2, h3⟩ := hP
  have hb0 : (0 : ℝ) ≤ ((q : ℝ) + k) * ε := by positivity
  unfold advFS
  apply prob_prod_le _ _ hb0
  intro ω
  set c := A.comp ω ()
  let zs : (X × (Fin k → M × Ch) × M) → List (FSQ X M Ch k) := fun o =>
    (List.finRange k).map (fun i => ⟨i, o.1, pre o.2.1 i, (o.2.1 i).1⟩)
  let c' := c.bind' (fun o => qAll (zs o))
  have hb : c'.Bounded (q + k) :=
    OComp.bounded_bind' c _ q k (hA ω ()) (fun o => by
      have e : (zs o).length = k := (List.length_map _).trans (List.length_finRange)
      exact OComp.numQ_mono _ _ _ _ (bounded_qAll _) (le_of_eq e))
  let Bz : FSQ X M Ch k → Ch → Prop := fun z v =>
    doom z.2.1 z.1.val z.2.2.1 ∧ ¬ doom z.2.1 (z.1.val + 1) (tsnoc z.2.2.1 (z.2.2.2, v))
  let B : List (FSQ X M Ch k × Ch) → FSQ X M Ch k → Ch → Prop := fun _ z v => Bz z v
  let emb : (x : FSQ X M Ch k) → (fun _ => Ch) x → Ch := fun _ v => v
  have hpt : ∀ H : FSQ X M Ch k → Ch,
      (¬ P.inL (c.eval H).1 ∧ fsAccept P H (c.eval H).1 (c.eval H).2.1 (c.eval H).2.2) →
      badAux B [] (wtab (embO emb H) c' []) := by
    intro H hw
    by_contra hbad
    have hO : embO emb H = H := rfl
    rw [hO] at hbad
    obtain ⟨hx, hc, hV⟩ := hw
    set o := c.eval H with ho
    have hmem := not_bad_mem Bz _ hbad
    have hsub := trace_sub_wtab H c' [] (by simp [Cons])
    have htr : c'.trace H = c.trace H ++ (zs o).map (fun z => (z, H z)) := by
      simp only [c', OComp.trace_bind', trace_qAll, ← ho]
    have hgood : ∀ i : Fin k, ¬ Bz ⟨i, o.1, pre o.2.1 i, (o.2.1 i).1⟩
        (H ⟨i, o.1, pre o.2.1 i, (o.2.1 i).1⟩) := by
      intro i
      have := hmem _ (hsub _ (by
        rw [htr]; apply List.mem_append_right
        rw [List.mem_map]
        exact ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩))
      simpa using this
    have chain : ∀ n (hn : n ≤ k), doom o.1 n (fun j : Fin n => o.2.1 ⟨j.val, by omega⟩) := by
      intro n
      induction n with
      | zero =>
        intro _
        have e : (fun j : Fin 0 => o.2.1 ⟨j.val, by omega⟩) = Fin.elim0 := funext (fun j => j.elim0)
        rw [e]; exact h1 _ hx
      | succ n ih =>
        intro hn
        have hd := ih (by omega)
        have hg := hgood ⟨n, by omega⟩
        simp only [Bz, not_and, not_not] at hg
        have := hg hd
        have hci := hc ⟨n, by omega⟩
        rw [← hci] at this
        convert this using 1
        funext j
        unfold tsnoc
        split_ifs with hj
        · rfl
        · have : j.val = n := by omega
          simp only [this]
    have := h3 o.1 o.2.1 o.2.2 (by simpa using chain k le_rfl)
    rw [this] at hV; exact Bool.false_ne_true hV
  rcases isEmpty_or_nonempty Ch with hCh | hCh
  · refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; exact hb0)
    intro H hw
    have hbd := hpt H hw
    have hne : wtab (embO emb H) c' [] ≠ [] := by
      intro he; rw [he] at hbd; exact hbd
    obtain ⟨e, -⟩ := List.exists_mem_of_ne_nil _ hne
    exact IsEmpty.false e.2
  refine le_trans (prob_mono (F := fun H => badAux B [] (wtab (embO emb H) c' [])) hpt) ?_
  have hBd : ∀ (L : List (FSQ X M Ch k × Ch)) (z : FSQ X M Ch k),
      prob (fun v : (fun _ => Ch) z => B L z (emb z v)) ≤ ε := by
    intro L z
    by_cases hd : doom z.2.1 z.1.val z.2.2.1
    · refine le_trans (prob_mono (F := fun v : Ch =>
          ¬ doom z.2.1 (z.1.val + 1) (tsnoc z.2.2.1 (z.2.2.2, v))) (fun v hv => hv.2)) ?_
      exact h2 z.2.1 z.1.val z.1.isLt z.2.2.1 hd z.2.2.2
    · refine le_trans (prob_mono (F := fun _ => False) (fun v hv => hd hv.1)) ?_
      rw [prob_false]; exact hε
  refine le_trans (bad_bound emb B (fun _ _ => ε) (fun _ => hCh) (fun L x _ => hBd L x) c') ?_
  apply avg_le _ _ hb0
  intro H
  rw [costAux_const]
  have hl := wtab_length (embO emb H) c' (q + k) [] hb
  simp only [List.length_nil, zero_add] at hl
  have : ((wtab (embO emb H) c' []).length : ℝ) ≤ (q : ℝ) + k := by exact_mod_cast hl
  nlinarith

end CityBCS

-- ===== FCount =====
namespace CityBCS

/-- Stars and bars: vectors in `{0,…,B-1}^r` with sum at most `S` number at most
`C(S + r, r)`. -/
lemma count_sum_le (B : ℕ) : ∀ r S,
    (Finset.univ.filter (fun v : Fin r → Fin B => ∑ i, (v i).val ≤ S)).card ≤
      Nat.choose (S + r) r := by
  intro r
  induction r with
  | zero =>
    intro S
    refine (Finset.card_le_univ _).trans ?_
    simp
  | succ r ih =>
    intro S
    rw [Finset.card_filter]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => Fin B))
      (fun p => if ∑ i, ((Fin.cons p.1 p.2 : Fin (r + 1) → Fin B) i).val ≤ S then 1 else 0)
      _ (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    let g : ℕ → ℕ := fun j => if j ≤ S then Nat.choose (S - j + r) r else 0
    have hstep : ∀ t : Fin B,
        (∑ w : Fin r → Fin B, if t.val + ∑ i, (w i).val ≤ S then 1 else 0) ≤ g t.val := by
      intro t
      simp only [g]
      split_ifs with ht
      · rw [← Finset.card_filter]
        refine le_trans (le_of_eq ?_) (ih (S - t.val))
        congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · apply le_of_eq
        apply Finset.sum_eq_zero
        intro w _; rw [if_neg]; omega
    refine le_trans (Finset.sum_le_sum fun t _ => hstep t) ?_
    rw [Fin.sum_univ_eq_sum_range g B]
    have h1 : ∑ j ∈ Finset.range B, g j =
        ∑ j ∈ (Finset.range B).filter (fun j => j ≤ S), Nat.choose (S - j + r) r := by
      rw [Finset.sum_filter]
    rw [h1]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (S + 1)) ?_
      (fun _ _ _ => Nat.zero_le _)) ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · have := Finset.sum_range_reflect (fun j => Nat.choose (j + r) r) (S + 1)
      simp only [Nat.add_sub_cancel] at this
      rw [this, Nat.sum_range_add_choose]
      apply le_of_eq; congr 1

end CityBCS

-- ===== FExt1 =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

section Fis
variable {X Ch : Type} (S : SigmaP X Ch) {r B : ℕ}

/-- `y` is an accepting point of slot `σ` at repetition `i`. -/
def mtk (σ : X × (Fin r → S.A)) (i : Fin r) (y : FQ S r) : Prop :=
  y.1 = σ.1 ∧ y.2.1 = σ.2 ∧ y.2.2.1 = i ∧ S.verify σ.1 (σ.2 i) y.2.2.2.1 y.2.2.2.2 = true

/-- Value of the first accepting point of slot `σ` at repetition `i` in the table. -/
noncomputable def firstAcc (L : List (FQ S r × Fin B)) (σ : X × (Fin r → S.A)) (i : Fin r) :
    Option (Fin B) :=
  (L.find? (fun e => decide (mtk S σ i e.1))).map Prod.snd

noncomputable def fill (L : List (FQ S r × Fin B)) (σ : X × (Fin r → S.A))
    (v : Fin r → Fin B) : Fin r → Fin B :=
  fun i => (firstAcc S L σ i).getD (v i)

noncomputable def Φσ (S' : ℕ) (L : List (FQ S r × Fin B)) (σ : X × (Fin r → S.A)) : ℝ :=
  prob (fun v : Fin r → Fin B => ∑ i, (fill S L σ v i).val ≤ S')

def slot (e : FQ S r × Fin B) : X × (Fin r → S.A) := (e.1.1, e.1.2.1)

noncomputable def slots (L : List (FQ S r × Fin B)) : Finset (X × (Fin r → S.A)) :=
  (L.map (slot S)).toFinset

noncomputable def Φt (S' : ℕ) (L : List (FQ S r × Fin B)) : ℝ :=
  ∑ σ ∈ slots S L, Φσ S S' L σ

lemma slots_card_le (L : List (FQ S r × Fin B)) : (slots S L).card ≤ L.length := by
  unfold slots; exact (List.toFinset_card_le _).trans (by simp)

lemma firstAcc_append (L : List (FQ S r × Fin B)) (y : FQ S r) (u : Fin B)
    (σ : X × (Fin r → S.A)) (i : Fin r) :
    firstAcc S (L ++ [(y, u)]) σ i =
      (firstAcc S L σ i).or (if mtk S σ i y then some u else none) := by
  unfold firstAcc
  rw [List.find?_append]
  cases h : L.find? (fun e => decide (mtk S σ i e.1)) with
  | some e => simp
  | none =>
    simp only [Option.none_or, Option.map_none, List.find?_cons, List.find?_nil]
    by_cases hm : mtk S σ i y <;> simp [hm]

lemma fill_append (L : List (FQ S r × Fin B)) (y : FQ S r) (u : Fin B)
    (σ : X × (Fin r → S.A)) (v : Fin r → Fin B) :
    fill S (L ++ [(y, u)]) σ v =
      fill S L σ (if mtk S σ y.2.2.1 y then Function.update v y.2.2.1 u else v) := by
  funext i
  unfold fill
  rw [firstAcc_append]
  cases firstAcc S L σ i with
  | some w => simp
  | none =>
    simp only [Option.none_or]
    by_cases hm : mtk S σ i y
    · have hi : y.2.2.1 = i := hm.2.2.1
      subst hi
      simp [hm]
    · simp only [hm, if_false, Option.getD_none]
      split_ifs with h2
      · have hne : i ≠ y.2.2.1 := by
          intro e; subst e; exact hm h2
        rw [Function.update_of_ne hne]
      · rfl

lemma sum_update_avg {r B : ℕ} (hB : 0 < B) (f : (Fin r → Fin B) → ℝ) (i₀ : Fin r) :
    ∑ u : Fin B, ∑ v : Fin r → Fin B, f (Function.update v i₀ u) =
      B * ∑ v : Fin r → Fin B, f v := by
  have := sum_split_eval (β := fun _ : Fin r => Fin B) i₀
    (fun v w => f (Function.update v i₀ w)) (fun v w w' => by simp)
  simp only [Function.update_eq_self] at this
  rw [this, ← Finset.sum_div, Fintype.card_fin]
  have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  field_simp

lemma Φσ_step (hB : 0 < B) (S' : ℕ) (L : List (FQ S r × Fin B)) (y : FQ S r)
    (σ : X × (Fin r → S.A)) :
    (∑ u : Fin B, Φσ S S' (L ++ [(y, u)]) σ) / B = Φσ S S' L σ := by
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold Φσ
  simp only [fill_append]
  by_cases hm : mtk S σ y.2.2.1 y
  · simp only [hm, if_true, prob_eq_sum, ← Finset.sum_div]
    rw [sum_update_avg hB (fun v => ind (∑ i, (fill S L σ v i).val ≤ S'))]
    field_simp
  · simp only [hm, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

lemma Φσ_not_mem (S' : ℕ) (L : List (FQ S r × Fin B)) (σ : X × (Fin r → S.A))
    (h : σ ∉ slots S L) :
    Φσ S S' L σ = prob (fun v : Fin r → Fin B => ∑ i, (v i).val ≤ S') := by
  unfold Φσ
  congr 1; funext v
  have : fill S L σ v = v := by
    funext i
    unfold fill firstAcc
    have hn : L.find? (fun e => decide (mtk S σ i e.1)) = none := by
      rw [List.find?_eq_none]
      intro e he hm
      apply h
      simp only [decide_eq_true_eq] at hm
      simp only [slots, List.mem_toFinset, List.mem_map]
      exact ⟨e, he, by simp [slot, hm.1, hm.2.1]⟩
    simp [hn]
  rw [this]

lemma slots_append (L : List (FQ S r × Fin B)) (y : FQ S r) (u : Fin B) :
    slots S (L ++ [(y, u)]) = insert (y.1, y.2.1) (slots S L) := by
  ext σ
  simp only [slots, List.map_append, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
    List.map_cons, List.map_nil, List.mem_singleton, Finset.mem_insert, slot]
  tauto

/-- The Fischlin potential is a martingale for fresh answers. -/
lemma Ψ_step (hB : 0 < B) (S' : ℕ) (κ : ℝ)
    (hκ : κ = prob (fun v : Fin r → Fin B => ∑ i, (v i).val ≤ S'))
    (L : List (FQ S r × Fin B)) (y : FQ S r) :
    (∑ u : Fin B, (Φt S S' (L ++ [(y, u)]) - κ * (slots S (L ++ [(y, u)])).card)) / B ≤
      Φt S S' L - κ * (slots S L).card := by
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold Φt
  simp only [slots_append]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sub_div, Finset.sum_div]
  simp only [Φσ_step S hB S' L y]
  by_cases hs : (y.1, y.2.1) ∈ slots S L
  · rw [Finset.insert_eq_of_mem hs]
    field_simp; rfl
  · rw [Finset.sum_insert hs, Finset.card_insert_of_notMem hs, Φσ_not_mem S S' L _ hs, ← hκ]
    push_cast
    field_simp
    ring_nf; rfl

end Fis

end CityBCS

-- ===== FExt =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

section FExt
variable {X Ch : Type} [Fintype X] [Fintype Ch] [DecidableEq X] [DecidableEq Ch]
  (S : SigmaP X Ch) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A] [DecidableEq S.Z] {r : ℕ}

lemma fext_rel (hss : S.SpecialSound) (x : X) (π : FProof S r) (tr : List (FQ S r)) (w : S.W)
    (h : fischlinExt S x π tr = some w) : S.Rel x w := by
  unfold fischlinExt at h
  obtain ⟨p, _, hp⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨p', _, hp'⟩ := List.exists_of_findSome?_eq_some hp
  split_ifs at hp' with hc
  obtain ⟨-, -, -, -, -, hne, hv1, hv2⟩ := hc
  simp only [Option.some.injEq] at hp'
  subst hp'
  exact hss _ _ _ _ _ _ hne hv1 hv2

lemma fext_some (x : X) (π : FProof S r) (tr : List (FQ S r)) (p p' : FQ S r)
    (hp : p ∈ tr ++ List.ofFn (fun i => (x, π.1, i, π.2.1 i, π.2.2 i)))
    (hp' : p' ∈ tr ++ List.ofFn (fun i => (x, π.1, i, π.2.1 i, π.2.2 i)))
    (hc : p.1 = x ∧ p'.1 = x ∧ p.2.1 = π.1 ∧ p'.2.1 = π.1 ∧ p.2.2.1 = p'.2.2.1 ∧
        p.2.2.2.1 ≠ p'.2.2.2.1 ∧ S.verify x (π.1 p.2.2.1) p.2.2.2.1 p.2.2.2.2 = true ∧
        S.verify x (π.1 p.2.2.1) p'.2.2.2.1 p'.2.2.2.2 = true) :
    ∃ w, fischlinExt S x π tr = some w := by
  by_contra hn
  push Not at hn
  have hnone : fischlinExt S x π tr = none := by
    cases h : fischlinExt S x π tr with
    | none => rfl
    | some w => exact absurd h (hn w)
  unfold fischlinExt at hnone
  rw [List.findSome?_eq_none_iff] at hnone
  have h1 := hnone p hp
  rw [List.findSome?_eq_none_iff] at h1
  have h2 := h1 p' hp'
  rw [if_pos hc] at h2
  exact Option.some_ne_none _ h2

end FExt

theorem fischlin_extract_proof {X Ch : Type} [Fintype X] [Fintype Ch] [DecidableEq X]
    [DecidableEq Ch] (S : SigmaP X Ch) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A]
    [DecidableEq S.Z] (hss : S.SpecialSound) (hur : S.UniqueResp) (r B S' q : ℕ)
    (A : OAdv Unit (FQ S r) (Fin B) (X × FProof S r)) (hA : A.Bounded q) :
    advFischlin S S' A ≤ ((q : ℝ) + 1) * (Nat.choose (S' + r) r : ℝ) / (B : ℝ) ^ r := by
  have hb0 : (0 : ℝ) ≤ ((q : ℝ) + 1) * (Nat.choose (S' + r) r : ℝ) / (B : ℝ) ^ r := by
    positivity
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    refine le_trans (prob_le_one _) ?_
    simp
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB
    unfold advFischlin
    refine le_trans (prob_mono (F := fun _ => False) ?_) (by rw [prob_false]; exact hb0)
    intro w _
    set o := (A.comp w.1 ()).eval w.2
    exact (w.2 (o.1, o.2.1, ⟨0, hr⟩, o.2.2.1 ⟨0, hr⟩, o.2.2.2 ⟨0, hr⟩)).elim0
  set κ : ℝ := prob (fun v : Fin r → Fin B => ∑ i, (v i).val ≤ S') with hκ
  have hκ0 : 0 ≤ κ := prob_nonneg _
  have hκb : κ ≤ (Nat.choose (S' + r) r : ℝ) / (B : ℝ) ^ r := by
    rw [hκ, prob_eq_sum]
    have : (∑ v : Fin r → Fin B, ind (∑ i, (v i).val ≤ S')) =
        ((Finset.univ.filter (fun v : Fin r → Fin B => ∑ i, (v i).val ≤ S')).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      apply Finset.sum_congr rfl; intro v _
      unfold ind; split_ifs <;> simp_all
    rw [this]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast count_sum_le B r S'
  have hmain : ((q : ℝ) + 1) * κ ≤ ((q : ℝ) + 1) * (Nat.choose (S' + r) r : ℝ) / (B : ℝ) ^ r := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hκb (by positivity)
  refine le_trans ?_ hmain
  unfold advFischlin
  apply prob_prod_le _ _ (by positivity)
  intro ω
  set c := A.comp ω ()
  let pts : X × FProof S r → List (FQ S r) := fun o =>
    List.ofFn (fun i => (o.1, o.2.1, i, o.2.2.1 i, o.2.2.2 i))
  let c' := c.bind' (fun o => qAll (pts o))
  let emb : (y : FQ S r) → (fun _ => Fin B) y → Fin B := fun _ v => v
  let Ψ : List (FQ S r × Fin B) → ℝ := fun L => Φt S S' L - κ * (slots S L).card
  have hne : ∀ y : FQ S r, Nonempty ((fun _ => Fin B) y) := fun _ => ⟨⟨0, hB⟩⟩
  have hΨ : ∀ (L : List (FQ S r × Fin B)) (y : FQ S r),
      (∑ v : Fin B, Ψ (L ++ [(y, emb y v)])) / Fintype.card ((fun _ => Fin B) y) ≤ Ψ L := by
    intro L y
    have := Ψ_step S hB S' κ hκ L y
    simpa [Ψ, emb] using this
  have key := exp_wtab emb Ψ hne (fun L y _ => hΨ L y) c' []
  have hO : ∀ H : FQ S r → Fin B, embO emb H = H := fun _ => rfl
  simp only [hO] at key
  have hΨ0 : Ψ [] = 0 := by simp [Ψ, Φt, slots]
  rw [hΨ0] at key
  -- pointwise bounds
  have hslots : ∀ H : FQ S r → Fin B, ((slots S (wtab H c' [])).card : ℝ) ≤ (q : ℝ) + 1 := by
    intro H
    have hcons0 : Cons H ([] : List (FQ S r × Fin B)) := by simp [Cons]
    set L1 := wtab H c []
    have hLf : wtab H c' [] = wtab H (qAll (pts (c.eval H))) L1 := wtab_bind' H c _ [] hcons0
    have hL1c : Cons H L1 := wtab_cons H c [] hcons0
    let e0 : FQ S r × Fin B := (((c.eval H).1, (c.eval H).2.1, ⟨0, hr⟩, (c.eval H).2.2.1 ⟨0, hr⟩,
      (c.eval H).2.2.2 ⟨0, hr⟩), ⟨0, hB⟩)
    have hsub : slots S (wtab H c' []) ⊆ slots S (L1 ++ [e0]) := by
      intro σ hσ
      simp only [slots, List.mem_toFinset, List.mem_map] at hσ ⊢
      obtain ⟨e, he, rfl⟩ := hσ
      rw [hLf] at he
      rcases wtab_keys H _ L1 hL1c e he with h | h
      · exact ⟨e, List.mem_append_left _ h, rfl⟩
      · rw [trace_qAll] at h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        simp only [pts, List.mem_ofFn] at hp
        obtain ⟨i, rfl⟩ := hp
        exact ⟨e0, by simp, by simp [slot, e0]⟩
    have h1 := Finset.card_le_card hsub
    have h3 : (slots S (L1 ++ [e0])).card ≤ L1.length + 1 := by
      have := slots_card_le S (L1 ++ [e0]); simpa using this
    have h4 : L1.length ≤ q := by
      have := wtab_length H c q [] (hA ω ()); simpa using this
    have : (slots S (wtab H c' [])).card ≤ q + 1 := by omega
    exact_mod_cast this
  have hΦ0 : ∀ L : List (FQ S r × Fin B), 0 ≤ Φt S S' L := fun L =>
    Finset.sum_nonneg fun σ _ => prob_nonneg _
  have hpt : ∀ H : FQ S r → Fin B,
      ind (fischlinAccept S S' H (c.eval H).1 (c.eval H).2 ∧
        ¬ ∃ wit, fischlinExt S (c.eval H).1 (c.eval H).2 ((c.trace H).map Prod.fst) = some wit ∧
          S.Rel (c.eval H).1 wit) ≤ Φt S S' (wtab H c' []) := by
    intro H
    by_cases hw : fischlinAccept S S' H (c.eval H).1 (c.eval H).2 ∧
        ¬ ∃ wit, fischlinExt S (c.eval H).1 (c.eval H).2 ((c.trace H).map Prod.fst) = some wit ∧
          S.Rel (c.eval H).1 wit
    swap
    · rw [ind_of_not hw]; exact hΦ0 _
    rw [ind_of hw]
    obtain ⟨⟨hver, hsum⟩, hnoext⟩ := hw
    set o := c.eval H with ho
    set Lf := wtab H c' []
    have hcons0 : Cons H ([] : List (FQ S r × Fin B)) := by simp [Cons]
    have hcons : Cons H Lf := wtab_cons H c' [] hcons0
    have htr : c'.trace H = c.trace H ++ (pts o).map (fun p => (p, H p)) := by
      simp only [c', OComp.trace_bind', trace_qAll, ← ho]
    have hsub : ∀ p ∈ c'.trace H, p ∈ Lf := trace_sub_wtab H c' [] hcons0
    set Lext := (c.trace H).map Prod.fst ++ pts o
    have hkeys : ∀ e ∈ Lf, e.1 ∈ Lext := by
      intro e he
      rcases wtab_keys H c' [] hcons0 e he with h | h
      · simp at h
      · rw [htr] at h
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (List.mem_map_of_mem h)
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          exact List.mem_append_right _ hp
    let pt : Fin r → FQ S r := fun i => (o.1, o.2.1, i, o.2.2.1 i, o.2.2.2 i)
    have hptm : ∀ i, (pt i, H (pt i)) ∈ Lf := by
      intro i; apply hsub; rw [htr]; apply List.mem_append_right
      exact List.mem_map.mpr ⟨pt i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
    have hptL : ∀ i, pt i ∈ Lext := fun i =>
      List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hfa : ∀ i, firstAcc S Lf (o.1, o.2.1) i = some (H (pt i)) := by
      intro i
      have hsome : (Lf.find? (fun e => decide (mtk S (o.1, o.2.1) i e.1))).isSome := by
        rw [List.find?_isSome]
        exact ⟨_, hptm i, by simp [mtk, pt, hver i]⟩
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
      have hem : e ∈ Lf := List.mem_of_find?_eq_some he
      have hmt : mtk S (o.1, o.2.1) i e.1 := by simpa using List.find?_some he
      obtain ⟨hx1, ha1, hi1, hv1⟩ := hmt
      have hc : e.1.2.2.2.1 = o.2.2.1 i := by
        by_contra hne
        obtain ⟨w, hw⟩ := fext_some S o.1 o.2 ((c.trace H).map Prod.fst) e.1 (pt i)
          (hkeys e hem) (hptL i) ⟨hx1, rfl, ha1, rfl, hi1, hne, by rw [hi1]; exact hv1,
            by rw [hi1]; exact hver i⟩
        exact hnoext ⟨w, hw, fext_rel S hss _ _ _ _ hw⟩
      have hz : e.1.2.2.2.2 = o.2.2.2 i := by
        apply hur o.1 (o.2.1 i) (o.2.2.1 i)
        · rw [← hc]; exact hv1
        · exact hver i
      have he1 : e.1 = pt i := by
        obtain ⟨⟨x', a', i', c', z'⟩, v'⟩ := e
        simp only at hx1 ha1 hi1 hc hz
        simp [pt, hx1, ha1, hi1, hc, hz]
      have he2 : e.2 = H e.1 := (hcons e hem).symm
      unfold firstAcc
      rw [he]
      simp [he2, he1]
    have hfill : ∀ v, fill S Lf (o.1, o.2.1) v = fun i => H (pt i) := by
      intro v; funext i; simp [fill, hfa i]
    have hone : Φσ S S' Lf (o.1, o.2.1) = 1 := by
      unfold Φσ
      simp only [hfill]
      rw [prob_eq_sum]
      have hc : (Fintype.card (Fin r → Fin B) : ℝ) ≠ 0 := by
        have : Nonempty (Fin r → Fin B) := ⟨fun _ => ⟨0, hB⟩⟩
        exact_mod_cast Fintype.card_ne_zero
      rw [Finset.sum_congr rfl (fun v _ => ind_of (show ∑ i, (H (pt i)).val ≤ S' from hsum))]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact div_self hc
    have hmem : (o.1, o.2.1) ∈ slots S Lf := by
      simp only [slots, List.mem_toFinset, List.mem_map]
      exact ⟨_, hptm ⟨0, hr⟩, rfl⟩
    rw [← hone]
    exact Finset.single_le_sum (f := fun σ => Φσ S S' Lf σ) (fun σ _ => prob_nonneg _) hmem
  -- conclude
  have hcard : (0 : ℝ) < Fintype.card (FQ S r → Fin B) := by
    have : Nonempty (FQ S r → Fin B) := ⟨fun _ => ⟨0, hB⟩⟩
    exact_mod_cast Fintype.card_pos
  rw [prob_eq_sum, div_le_iff₀ hcard]
  have hk2 : ∑ H : FQ S r → Fin B, Ψ (wtab H c' []) ≤ 0 := by
    have := (div_le_iff₀ hcard).mp key; simpa using this
  calc ∑ H : FQ S r → Fin B, ind (fischlinAccept S S' H (c.eval H).1 (c.eval H).2 ∧
        ¬ ∃ wit, fischlinExt S (c.eval H).1 (c.eval H).2 ((c.trace H).map Prod.fst) = some wit ∧
          S.Rel (c.eval H).1 wit)
      ≤ ∑ H : FQ S r → Fin B, Φt S S' (wtab H c' []) := Finset.sum_le_sum fun H _ => hpt H
    _ = ∑ H : FQ S r → Fin B, Ψ (wtab H c' []) +
          ∑ H : FQ S r → Fin B, κ * (slots S (wtab H c' [])).card := by
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro H _; simp [Ψ]
    _ ≤ 0 + ∑ _H : FQ S r → Fin B, κ * ((q : ℝ) + 1) := by
        apply add_le_add hk2
        exact Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (hslots H) hκ0
    _ = ((q : ℝ) + 1) * κ * Fintype.card (FQ S r → Fin B) := by
        simp [Finset.sum_const, Finset.card_univ]; ring

end CityBCS

open CityBCS in
theorem solution {X Ch : Type} [Fintype X] [Fintype Ch] [DecidableEq X]
    [DecidableEq Ch] (S : SigmaP X Ch) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A]
    [DecidableEq S.Z] (hss : S.SpecialSound) (hur : S.UniqueResp) (r B S' q : ℕ)
    (A : OAdv Unit (FQ S r) (Fin B) (X × FProof S r)) (hA : A.Bounded q) :
    advFischlin S S' A ≤ ((q : ℝ) + 1) * (Nat.choose (S' + r) r : ℝ) / (B : ℝ) ^ r :=
  CityBCS.fischlin_extract_proof S hss hur r B S' q A hA
