-- Prove2me | solution 1 for CityBCS.fischlin_complete
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:40:52.419264+00:00
-- url     : https://prove2.me/submissions/e874ad69-db83-45a3-ac66-7a42edbf8bbd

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

-- ===== FComplete =====
namespace CityBCS

open Classical

set_option linter.unusedSectionVars false

lemma ind_exists_le {ι : Type} [Fintype ι] (E : ι → Prop) :
    ind (∃ i, E i) ≤ ∑ i, ind (E i) := by
  by_cases h : ∃ i, E i
  · obtain ⟨i, hi⟩ := h
    rw [ind_of ⟨i, hi⟩]
    calc (1 : ℝ) = ind (E i) := (ind_of hi).symm
      _ ≤ ∑ j, ind (E j) :=
        Finset.single_le_sum (f := fun j => ind (E j)) (fun j _ => ind_nonneg _)
          (Finset.mem_univ i)
  · rw [ind_of_not h]; exact Finset.sum_nonneg fun _ _ => ind_nonneg _

lemma prob_exists_le {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  simp only [prob_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun ω _ => ind_exists_le _

/-- Avoiding the value `0` on distinct points. -/
lemma prob_avoid {P : Type} [Fintype P] [DecidableEq P] {B : ℕ} (hB : 0 < B) (l : List P)
    (hl : l.Nodup) :
    prob (fun H : P → Fin B => ∀ y ∈ l, (H y).val ≠ 0) = (1 - 1 / (B : ℝ)) ^ l.length := by
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have hne : Nonempty (P → Fin B) := ⟨fun _ => ⟨0, hB⟩⟩
  have hcp : (Fintype.card (P → Fin B) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  induction l with
  | nil => simp [prob_eq_sum, ind_of]; intro h; omega
  | cons y l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2
    rw [prob_eq_sum] at ih' ⊢
    let G : (P → Fin B) → Fin B → ℝ := fun H v => ind (v.val ≠ 0) * ind (∀ z ∈ l, (H z).val ≠ 0)
    have hG : ∀ H w v, G (Function.update H y w) v = G H v := by
      intro H w v
      simp only [G]
      congr 2
      apply propext
      apply forall_congr'; intro z; apply imp_congr_right; intro hz
      have : z ≠ y := fun e => hl.1 (e ▸ hz)
      rw [Function.update_of_ne this]
    have e : ∀ H : P → Fin B, ind (∀ z ∈ y :: l, (H z).val ≠ 0) = G H (H y) := by
      intro H
      simp only [G, List.mem_cons, forall_eq_or_imp]
      unfold ind; split_ifs <;> simp_all
    simp only [e]
    have := sum_split_eval (β := fun _ : P => Fin B) y G hG
    rw [this]
    simp only [G, ← Finset.mul_sum]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    have hcnt : ∑ v : Fin B, ind (v.val ≠ 0) = (B : ℝ) - 1 := by
      have h1 : ∑ v : Fin B, ind (v.val ≠ 0) = ∑ v : Fin B, (1 - ind (v.val = 0)) := by
        apply Finset.sum_congr rfl; intro v _; unfold ind; split_ifs <;> simp_all
      rw [h1, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Finset.sum_eq_single ⟨0, hB⟩]
      · rw [ind_of rfl]
      · intro b _ hb; apply ind_of_not; intro h; apply hb; ext; simpa using h
      · simp
    rw [hcnt, List.length_cons, pow_succ, ← ih']
    simp only [Fintype.card_fin]
    field_simp

theorem fischlin_complete_proof {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (S : SigmaP X (Fin m)) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A] [DecidableEq S.Z]
    (hc : S.Complete) (r B S' : ℕ) (x : X) (w : S.W) (hw : S.Rel x w) :
    fischlinCompErr S r B S' x w ≤ (r : ℝ) * (1 - 1 / (B : ℝ)) ^ m := by
  unfold fischlinCompErr
  let E : Fin r → (Fin r → S.Rho) × (FQ S r → Fin B) → Prop := fun i v =>
    ∀ c : Fin m, (v.2 (x, (fun j => S.commit x w (v.1 j)), i, c,
      S.respond x w (v.1 i) c)).val ≠ 0
  have hsub : ∀ v : (Fin r → S.Rho) × (FQ S r → Fin B),
      (∀ π, fischlinHonest S v.2 x w v.1 = some π → ¬ fischlinAccept S S' v.2 x π) →
        ∃ i, E i v := by
    intro v hv
    by_contra hn
    push Not at hn
    simp only [E] at hn
    push Not at hn
    set a := fun j => S.commit x w (v.1 j)
    let cs := fun i : Fin r => (List.finRange m).find?
      (fun c => decide ((v.2 (x, a, i, c, S.respond x w (v.1 i) c)).val = 0))
    have hs : ∀ i, (cs i).isSome := by
      intro i
      obtain ⟨c, hc0⟩ := hn i
      rw [List.find?_isSome]
      exact ⟨c, List.mem_finRange c, by simpa using hc0⟩
    have hval : ∀ i, (v.2 (x, a, i, (cs i).get (hs i),
        S.respond x w (v.1 i) ((cs i).get (hs i)))).val = 0 := by
      intro i
      have := List.find?_some (Option.some_get (hs i)).symm
      simpa using this
    have hh : fischlinHonest S v.2 x w v.1 = some (a, fun i => (cs i).get (hs i),
        fun i => S.respond x w (v.1 i) ((cs i).get (hs i))) := by
      rw [fischlinHonest, dif_pos hs]
    apply hv _ hh
    refine ⟨fun i => hc x w hw (v.1 i) _, ?_⟩
    simp only [hval, Finset.sum_const_zero]
    exact Nat.zero_le _
  refine le_trans (prob_mono hsub) (le_trans (prob_exists_le E) ?_)
  have hbound : ∀ i, prob (E i) ≤ (1 - 1 / (B : ℝ)) ^ m := by
    intro i
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB; simpa using prob_le_one (E i)
    · apply prob_prod_le _ _ (by
        apply pow_nonneg; rw [sub_nonneg]
        apply div_le_one_of_le₀ (by exact_mod_cast hB) (Nat.cast_nonneg _))
      intro ρ
      let pt : Fin m → FQ S r := fun c =>
        (x, (fun j => S.commit x w (ρ j)), i, c, S.respond x w (ρ i) c)
      have hinj : Function.Injective pt := by
        intro c c' h; simp only [pt, Prod.mk.injEq] at h; exact h.2.2.2.1
      have := prob_avoid (P := FQ S r) hB ((List.finRange m).map pt)
        ((List.nodup_finRange m).map hinj)
      simp only [List.length_map, List.length_finRange] at this
      rw [← this]
      apply le_of_eq
      congr 1
      funext H
      simp only [E, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, pt]
  calc ∑ i, prob (E i) ≤ ∑ _i : Fin r, (1 - 1 / (B : ℝ)) ^ m :=
        Finset.sum_le_sum fun i _ => hbound i
    _ = _ := by simp

end CityBCS

open CityBCS in
theorem solution {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (S : SigmaP X (Fin m)) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A] [DecidableEq S.Z]
    (hc : S.Complete) (r B S' : ℕ) (x : X) (w : S.W) (hw : S.Rel x w) :
    fischlinCompErr S r B S' x w ≤ (r : ℝ) * (1 - 1 / (B : ℝ)) ^ m :=
  CityBCS.fischlin_complete_proof S hc r B S' x w hw
