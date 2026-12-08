-- Prove2me | solution 1 for CityROM.br_cca
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:29.451847+00:00
-- url     : https://prove2.me/submissions/fe73dc6c-252a-40fa-8e40-b00bfb17be4b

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

section Lazy
variable {D R α : Type}

/-- `H` overridden by the table `L`. -/
def ovr [DecidableEq D] (L : List (D × R)) (H : D → R) : D → R :=
  fun x => (L.lookup x).getD (H x)

lemma ovr_nil [DecidableEq D] (H : D → R) : ovr [] H = H := by
  funext x; simp [ovr]

lemma ovr_append_of_none [DecidableEq D] (L : List (D × R)) (H : D → R) (x : D)
    (hx : L.lookup x = none) : ovr (L ++ [(x, H x)]) H = ovr L H := by
  funext z
  simp only [ovr, List.lookup_append]
  rcases hL : L.lookup z with _ | r
  · by_cases hz : z = x
    · subst hz; simp
    · have hb : (z == x) = false := beq_eq_false_iff_ne.mpr hz
      simp [List.lookup, hb]
  · simp

lemma ovr_update_of_mem [DecidableEq D] (L : List (D × R)) (H : D → R) (x : D) (v w : R) :
    ovr (L ++ [(x, v)]) (Function.update H x w) = ovr (L ++ [(x, v)]) H := by
  funext z
  simp only [ovr, List.lookup_append]
  by_cases hz : z = x
  · subst hz
    cases L.lookup z <;> simp
  · simp [hz]

lemma bounded_query {Q : Type} (x : Q) (k : R → OComp Q R α) (n : ℕ) :
    (OComp.query x k).Bounded n ↔ 0 < n ∧ ∀ r, (k r).Bounded (n - 1) := by
  simp [OComp.Bounded, OComp.NumQ]

lemma lazy_update [DecidableEq D] [Inhabited R] {m : ℕ} (c : OComp D R α) :
    ∀ (L : List (D × R)) (t : Fin m → R) (j : Fin m) (w : R), j.val < L.length →
      c.lazy (Function.update t j w) L = c.lazy t L := by
  induction c with
  | ret a => intros; rfl
  | query x k ih =>
    intro L t j w hj
    simp only [OComp.lazy]
    cases h : L.lookup x with
    | some r => exact ih r L t j w hj
    | none =>
      simp only
      by_cases hl : L.length < m
      · simp only [hl, dite_true]
        have hne : (⟨L.length, hl⟩ : Fin m) ≠ j := by
          intro he; rw [← he] at hj; simp at hj
        rw [Function.update_of_ne hne]
        exact ih _ _ t j w (by simp; omega)
      · simp only [hl, dite_false]
        exact ih _ _ t j w (by simp; omega)

theorem lazy_gen [Fintype D] [Fintype R] [DecidableEq D] [Inhabited R] (q : ℕ)
    (E : α → Prop) (c : OComp D R α) :
    ∀ (n : ℕ) (L : List (D × R)), c.Bounded n → L.length + n ≤ q →
      prob (fun t : Fin q → R => E (c.lazy t L)) =
        prob (fun H : D → R => E (c.eval (ovr L H))) := by
  induction c with
  | ret a =>
    intro n L _ _
    simp only [OComp.lazy, OComp.eval]
    rw [prob_const, prob_const]
  | query x k ih =>
    intro n L hb hn
    rw [bounded_query] at hb
    obtain ⟨hn0, hk⟩ := hb
    simp only [OComp.lazy, OComp.eval]
    cases h : L.lookup x with
    | some r =>
      have : ovr L = fun H z => ((L.lookup z).getD (H z)) := rfl
      have hx : ∀ H : D → R, ovr L H x = r := by intro H; simp [ovr, h]
      simp only [hx]
      exact ih r (n - 1) L (hk r) (by omega)
    | none =>
      simp only
      have hl : L.length < q := by omega
      simp only [hl, dite_true]
      have hx : ∀ H : D → R, ovr L H x = H x := by intro H; simp [ovr, h]
      simp only [hx]
      -- left side
      have hL := prob_split (I := Fin q) (R := R) ⟨L.length, hl⟩
        (fun t v => E ((k v).lazy t (L ++ [(x, v)])))
        (fun t w v => by
          rw [lazy_update]
          simp)
      rw [hL]
      -- right side
      have hR0 : ∀ H : D → R, E ((k (H x)).eval (ovr L H)) ↔
          E ((k (H x)).eval (ovr (L ++ [(x, H x)]) H)) := by
        intro H; rw [ovr_append_of_none L H x h]
      rw [prob_congr hR0]
      have hR := prob_split (I := D) (R := R) x
        (fun H v => E ((k v).eval (ovr (L ++ [(x, v)]) H)))
        (fun H w v => by rw [ovr_update_of_mem])
      rw [hR]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      exact ih v (n - 1) (L ++ [(x, v)]) (hk v) (by simp; omega)

theorem lazy_eager_proof {D R α : Type} [Fintype D] [Fintype R] [DecidableEq D] [Inhabited R]
    (q : ℕ) (c : OComp D R α) (hc : c.Bounded q) (E : α → Prop) :
    prob (fun H : D → R => E (c.eval H)) = prob (fun t : Fin q → R => E (c.lazy t [])) := by
  rw [lazy_gen q E c q [] hc (by simp)]
  simp only [ovr_nil]

end Lazy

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

lemma prob_prod_abs_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E1 : α × β → Prop) (E2 B : α × γ → Prop)
    (h : ∀ a, |prob (fun b => E1 (a, b)) - prob (fun c => E2 (a, c))| ≤ prob (fun c => B (a, c))) :
    |prob E1 - prob E2| ≤ prob B := by
  rw [prob_prod E1, prob_prod E2, prob_prod B, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => h a)

lemma prob_prod_congr {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E1 : α × β → Prop) (E2 : α × γ → Prop)
    (h : ∀ a, prob (fun b => E1 (a, b)) = prob (fun c => E2 (a, c))) : prob E1 = prob E2 := by
  rw [prob_prod E1, prob_prod E2]; simp only [h]

/-- Reprogramming a uniform function at one point. -/
lemma prob_reprog {X M : Type} [Fintype X] [DecidableEq X] [Fintype M] (r : X)
    (F : (X → M) → M → Prop) :
    prob (fun G : X → M => F G (G r)) =
      prob (fun p : M × (X → M) => F (Function.update p.2 r p.1) p.1) := by
  have h1 := prob_split (I := X) (R := M) r (fun G v => F (Function.update G r v) v)
    (fun G w v => by simp)
  simp only [Function.update_eq_self] at h1
  rw [h1, prob_prod]

/-- Translation invariance of a uniform group element. -/
lemma prob_add_right {M : Type} [AddCommGroup M] [Fintype M] (m : M) (F : M → Prop) :
    prob (fun v : M => F (v + m)) = prob F :=
  prob_equiv (Equiv.addRight m) F

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section CCA1

variable {X M T : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
  [DecidableEq M] [Fintype T] [DecidableEq T]

/-- Replace row `r` of `H` by `ψ`. -/
def rowUpd (H : X × M → T) (r : X) (ψ : M → T) : X × M → T :=
  fun p => if p.1 = r then ψ p.2 else H p

lemma rowUpd_self (H : X × M → T) (r : X) : rowUpd H r (fun m => H (r, m)) = H := by
  funext p; unfold rowUpd; split_ifs with h
  · rw [← h]
  · rfl

lemma rowUpd_rowUpd (H : X × M → T) (r : X) (ψ ψ' : M → T) :
    rowUpd (rowUpd H r ψ) r ψ' = rowUpd H r ψ' := by
  funext p; unfold rowUpd; split_ifs <;> rfl

lemma rowUpd_row (H : X × M → T) (r : X) (ψ : M → T) : (fun m => rowUpd H r ψ (r, m)) = ψ := by
  funext m; simp [rowUpd]

lemma rowUpd_of_ne (H : X × M → T) (r : X) (ψ : M → T) (p : X × M) (h : p.1 ≠ r) :
    rowUpd H r ψ p = H p := by simp [rowUpd, h]

/-- The row-swap involution on `(M → T) × (X × M → T)`. -/
def rowSwap (r : X) (w : (M → T) × (X × M → T)) : (M → T) × (X × M → T) :=
  (fun m => w.2 (r, m), rowUpd w.2 r w.1)

lemma rowSwap_invol (r : X) : Function.Involutive (rowSwap (M := M) (T := T) r) := by
  rintro ⟨ψ, H⟩
  simp only [rowSwap, rowUpd_row, rowUpd_rowUpd, rowUpd_self]

/-- Reprogramming a uniform function at one row. -/
lemma prob_reprog_row (r : X) (F : (X × M → T) → (M → T) → Prop) :
    prob (fun H : X × M → T => F H (fun m => H (r, m))) =
      prob (fun p : (M → T) × (X × M → T) => F (rowUpd p.2 r p.1) p.1) := by
  have e := prob_equiv (Function.Involutive.toPerm _ (rowSwap_invol (M := M) (T := T) r))
    (fun p : (M → T) × (X × M → T) => F p.2 (fun m => p.2 (r, m)))
  simp only [Function.Involutive.coe_toPerm, rowSwap, rowUpd_row] at e
  rw [e, prob_prod]
  rcases isEmpty_or_nonempty (M → T) with h | h
  · have : IsEmpty (X × M → T) := ⟨fun H => h.false (fun m => H (r, m))⟩
    rw [prob_eq_sum]; simp
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (M → T) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

def ccaReal (P : TDP X) (t : P.T) (G : X → M) (H : X × M → T) (y : X) (v : M) (ψ : M → T)
    (b : Bool) : Option (X × M × T) → DQ X M T → DA X M T × Option (X × M × T)
  | none, .chal m₀ m₁ =>
    (.ct (some (y, v + (if b then m₁ else m₀), ψ (if b then m₁ else m₀))),
      some (y, v + (if b then m₁ else m₀), ψ (if b then m₁ else m₀)))
  | some c, .chal _ _ => (.ct none, some c)
  | s, .g x => (.gv (G x), s)
  | s, .h r x => (.hv (H (r, x)), s)
  | s, .dec c => (.pt (if s = some c then none else brDec P t G H c), s)

lemma ccaO_eq (P : TDP X) (k : P.K) (t : P.T) (G : X → M) (H : X × M → T) (r : X) (b : Bool) :
    ccaO P k t G H r b = ccaReal P t G H (P.f k r) (G r) (fun m => H (r, m)) b := by
  funext s q; cases s <;> cases q <;> rfl

/-- The plaintext extractor. -/
def extr (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (LH : List (X × M))
    (ct : X × M × T) : Option M :=
  (LH.find? (fun p => decide (P.f k p.1 = ct.1 ∧ G p.1 + p.2 = ct.2.1 ∧ H p = ct.2.2))).map
    Prod.snd

def ccaMid (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (y : X) (v : M) (ψ : M → T)
    (b : Bool) : SimSt X M T → DQ X M T → DA X M T × SimSt X M T
  | (none, LG, LH), .chal m₀ m₁ =>
    (.ct (some (y, v + (if b then m₁ else m₀), ψ (if b then m₁ else m₀))),
      (some (y, v + (if b then m₁ else m₀), ψ (if b then m₁ else m₀)), LG, LH))
  | (some s, LG, LH), .chal _ _ => (.ct none, (some s, LG, LH))
  | (s, LG, LH), .g x => (.gv (G x), (s, LG ++ [x], LH))
  | (s, LG, LH), .h r x => (.hv (H (r, x)), (s, LG, LH ++ [(r, x)]))
  | (s, LG, LH), .dec ct =>
    (.pt (if s = some ct then none else extr P k G H LH ct), (s, LG, LH))

/-- No query at `r` has been logged. -/
def noR (r : X) (s : SimSt X M T) : Prop := r ∉ s.2.1 ∧ ∀ p ∈ s.2.2, p.1 ≠ r

def askR (r : X) : DQ X M T → Prop
  | .g x => x = r
  | .h r' _ => r' = r
  | _ => False

/-- The real decryption differs from the extractor. -/
def decDiff (P : TDP X) (k : P.K) (t : P.T) (G' : X → M) (H' : X × M → T) (G : X → M)
    (H : X × M → T) (s : SimSt X M T) : DQ X M T → Prop
  | .dec ct => (if s.1 = some ct then none else brDec P t G' H' ct) ≠
      (if s.1 = some ct then none else extr P k G H s.2.2 ct)
  | _ => False

lemma real_mid (P : TDP X) (k : P.K) (t : P.T) (G : X → M) (H : X × M → T) (y r : X) (v : M)
    (ψ : M → T) (b : Bool) (c : OComp (DQ X M T) (DA X M T) Bool) (s : SimSt X M T)
    (hs : noR r s)
    (h : ¬ OComp.hitsBad (ccaMid P k G H y v ψ b) (fun s q => askR r q ∨
      (noR r s ∧ decDiff P k t (Function.update G r v) (rowUpd H r ψ) G H s q)) c s) :
    (c.run (ccaReal P t (Function.update G r v) (rowUpd H r ψ) y v ψ b) s.1).1 =
      (c.run (ccaMid P k G H y v ψ b) s).1 := by
  refine (OComp.run_until_bad _ _ (fun s1 s2 => s1 = s2.1 ∧ noR r s2) _ ?_ c s.1 s ⟨rfl, hs⟩ h).1
  rintro s1 ⟨s, LG, LH⟩ x ⟨hs1, hnr⟩ hx
  simp only at hs1
  subst hs1
  simp only [not_or] at hx
  obtain ⟨hx1, hx2⟩ := hx
  cases x with
  | chal m₀ m₁ => cases s1 <;> exact ⟨rfl, rfl, hnr⟩
  | g z =>
    have hz : z ≠ r := hx1
    have hn' : noR r (s1, LG ++ [z], LH) := by
      simp only [noR] at hnr ⊢
      exact ⟨by simp [hnr.1, Ne.symm hz], hnr.2⟩
    cases s1 <;> exact ⟨by simp [ccaReal, ccaMid, Function.update_of_ne hz], rfl, hn'⟩
  | h r' z =>
    have hz : r' ≠ r := hx1
    have hn' : noR r (s1, LG, LH ++ [(r', z)]) := by
      simp only [noR] at hnr ⊢
      refine ⟨hnr.1, ?_⟩
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hnr.2 p hp
      · exact hz
    cases s1 <;> exact ⟨by simp [ccaReal, ccaMid, rowUpd, hz], rfl, hn'⟩
  | dec ct =>
    have hd : ¬ decDiff P k t (Function.update G r v) (rowUpd H r ψ) G H (s1, LG, LH) (.dec ct) :=
      fun hd => hx2 ⟨hnr, hd⟩
    simp only [decDiff, ne_eq, not_not] at hd
    cases s1 <;> exact ⟨by simpa [ccaReal, ccaMid] using hd, rfl, hnr⟩

/-- Logs only grow; an `askR` query leaves `r` in a log. -/
lemma mid_log (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (y : X) (v : M) (ψ : M → T)
    (b : Bool) (r : X) (c : OComp (DQ X M T) (DA X M T) Bool) :
    ∀ s : SimSt X M T, (¬ noR r s → ¬ noR r (c.run (ccaMid P k G H y v ψ b) s).2) ∧
      (OComp.hitsBad (ccaMid P k G H y v ψ b) (fun _ q => askR r q) c s →
        ¬ noR r (c.run (ccaMid P k G H y v ψ b) s).2) := by
  have step : ∀ (s : SimSt X M T) x, noR r (ccaMid P k G H y v ψ b s x).2 → noR r s := by
    rintro ⟨s, LG, LH⟩ x hn
    cases x with
    | chal m₀ m₁ => cases s <;> exact hn
    | g z =>
      simp only [ccaMid, noR, List.mem_append, not_or] at hn ⊢
      exact ⟨hn.1.1, hn.2⟩
    | h r' z =>
      simp only [ccaMid, noR, List.mem_append] at hn ⊢
      exact ⟨hn.1, fun p hp => hn.2 p (Or.inl hp)⟩
    | dec ct => cases s <;> exact hn
  induction c with
  | ret a => intro s; exact ⟨id, fun h => absurd h id⟩
  | query x k' ih =>
    intro s
    obtain ⟨ih1, ih2⟩ := ih ((ccaMid P k G H y v ψ b s x).1) (ccaMid P k G H y v ψ b s x).2
    refine ⟨fun hs => ih1 (fun hn => hs (step s x hn)), ?_⟩
    intro hb
    simp only [OComp.hitsBad] at hb
    rcases hb with hb | hb
    · apply ih1
      obtain ⟨s0, LG, LH⟩ := s
      cases x with
      | g z =>
        simp only [askR] at hb; subst hb
        intro hn; exact hn.1 (by simp [ccaMid])
      | h r' z =>
        simp only [askR] at hb; subst hb
        intro hn; exact hn.2 (r', z) (by simp [ccaMid]) rfl
      | chal _ _ => exact absurd hb id
      | dec _ => exact absurd hb id
    · exact ih2 hb

lemma mid_post (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (y : X) (b : Bool)
    (c : OComp (DQ X M T) (DA X M T) Bool) :
    ∀ ct LG LH (v : M) (ψ : M → T) (c'' : M) (τ : T),
      c.run (ccaMid P k G H y v ψ b) (some ct, LG, LH) =
        c.run (ccaSimO P k G H y c'' τ) (some ct, LG, LH) := by
  induction c with
  | ret a => intros; rfl
  | query x k' ih =>
    intro ct LG LH v ψ c'' τ
    cases x with
    | chal m₀ m₁ => simp only [OComp.run, ccaMid, ccaSimO]; exact ih _ _ _ _ _ _ _ _
    | g z => simp only [OComp.run, ccaMid, ccaSimO]; exact ih _ _ _ _ _ _ _ _
    | h r z => simp only [OComp.run, ccaMid, ccaSimO]; exact ih _ _ _ _ _ _ _ _
    | dec ct' =>
      simp only [OComp.run, ccaMid, ccaSimO, extr]; exact ih _ _ _ _ _ _ _ _

lemma prob_eval_unif (m : M) (F : T → Prop) :
    prob (fun ψ : M → T => F (ψ m)) = prob F := by
  rw [prob_split (I := M) (R := T) m (fun _ v => F v) (fun _ _ _ => Iff.rfl)]
  rcases isEmpty_or_nonempty T with h | h
  · rw [prob_eq_sum]; simp
  · simp only [prob_const]; rw [prob_eq_sum]

lemma mid_sim (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (y : X) (b : Bool)
    (E : Bool × SimSt X M T → Prop) (c : OComp (DQ X M T) (DA X M T) Bool) :
    ∀ LG LH, prob (fun p : M × (M → T) => E (c.run (ccaMid P k G H y p.1 p.2 b) (none, LG, LH))) =
      prob (fun p : M × T => E (c.run (ccaSimO P k G H y p.1 p.2) (none, LG, LH))) := by
  induction c with
  | ret a =>
    intro LG LH
    simp only [OComp.run]
    rcases isEmpty_or_nonempty T with hT | hT
    · have : IsEmpty (M → T) := ⟨fun ψ => hT.false (ψ 0)⟩
      rw [prob_eq_sum, prob_eq_sum]; simp
    · rw [prob_const, prob_const]
  | query x k' ih =>
    intro LG LH
    cases x with
    | chal m₀ m₁ =>
      simp only [OComp.run, ccaMid, ccaSimO]
      set mb := if b then m₁ else m₀
      let F : M × T → Prop := fun p =>
        E ((k' (.ct (some (y, p.1, p.2)))).run (ccaSimO P k G H y p.1 p.2)
          (some (y, p.1, p.2), LG, LH))
      have hL : ∀ p : M × (M → T),
          E ((k' (.ct (some (y, p.1 + mb, p.2 mb)))).run (ccaMid P k G H y p.1 p.2 b)
            (some (y, p.1 + mb, p.2 mb), LG, LH)) ↔ F (p.1 + mb, p.2 mb) := by
        intro p; simp only [F]; rw [mid_post]
      rw [prob_congr hL, prob_prod, prob_prod]
      congr 1
      rw [Finset.sum_congr rfl (fun x _ => prob_eval_unif mb (fun τ => F (x + mb, τ)))]
      exact Equiv.sum_comp (Equiv.addRight mb) (fun a => prob (fun τ => F (a, τ)))
    | g z => simp only [OComp.run, ccaMid, ccaSimO]; exact ih _ _ _
    | h r z => simp only [OComp.run, ccaMid, ccaSimO]; exact ih _ _ _
    | dec ct => simp only [OComp.run, ccaMid, ccaSimO, extr]; exact ih _ _ _

end CCA1

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section CCA2

variable {X M T : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
  [DecidableEq M] [Fintype T] [DecidableEq T]

lemma tdp_surj {P : TDP X} (hP : P.Correct) (g : P.G) (a : X) :
    P.f (P.key g) (P.inv (P.td g) a) = a := by
  have hinj : Function.Injective (P.f (P.key g)) :=
    Function.LeftInverse.injective (g := P.inv (P.td g)) (fun x => hP g x)
  obtain ⟨x0, rfl⟩ := (Finite.injective_iff_surjective.mp hinj) a
  rw [hP g x0]

lemma extr_congr (P : TDP X) (k : P.K) (G : X → M) (H H' : X × M → T) (LH : List (X × M))
    (ct : X × M × T) (h : ∀ p ∈ LH, H p = H' p) : extr P k G H LH ct = extr P k G H' LH ct := by
  unfold extr
  congr 1
  induction LH with
  | nil => rfl
  | cons p LH ih =>
    simp only [List.find?_cons]
    rw [h p (by simp), ih (fun q hq => h q (by simp [hq]))]

lemma mid_noR_step (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (y : X) (v : M)
    (ψ : M → T) (b : Bool) (r : X) :
    ∀ (s : SimSt X M T) x, noR r (ccaMid P k G H y v ψ b s x).2 → noR r s := by
  rintro ⟨s, LG, LH⟩ x hn
  cases x with
  | chal m₀ m₁ => cases s <;> exact hn
  | g z =>
    simp only [ccaMid, noR, List.mem_append, not_or] at hn ⊢
    exact ⟨hn.1.1, hn.2⟩
  | h r' z =>
    simp only [ccaMid, noR, List.mem_append] at hn ⊢
    exact ⟨hn.1, fun p hp => hn.2 p (Or.inl hp)⟩
  | dec ct => cases s <;> exact hn

lemma noR_of_hits {S Q R : Type} (O : S → Q → R × S) (N : S → Prop) (Dd : S → Q → Prop)
    (step : ∀ s x, N (O s x).2 → N s) {α : Type} (c : OComp Q R α) :
    ∀ s, OComp.hitsBad O (fun s q => N s ∧ Dd s q) c s → N s := by
  induction c with
  | ret a => intro s h; exact absurd h id
  | query x k ih =>
    intro s h
    simp only [OComp.hitsBad] at h
    rcases h with h | h
    · exact h.1
    · exact step s x (ih _ _ h)

lemma prob_point {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] (u : I) (c : R) :
    prob (fun h : I → R => h u = c) ≤ 1 / Fintype.card R := by
  rw [prob_split (I := I) (R := R) u (fun _ w => w = c) (fun _ _ _ => Iff.rfl)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rcases isEmpty_or_nonempty (I → R) with h | h
  · simp [prob_eq_sum]
  · simp only [prob_const]
    calc (∑ w : R, ind (w = c)) = 1 := by simp [ind_eq_ite]
      _ ≤ 1 := le_refl _

lemma ovr_of_none {D R : Type} [DecidableEq D] (L : List (D × R)) (h : D → R) (u : D)
    (hu : L.lookup u = none) : ovr L h u = h u := by simp [ovr, hu]

lemma ovr_of_some {D R : Type} [DecidableEq D] (L : List (D × R)) (h : D → R) (u : D) (w : R)
    (hu : L.lookup u = some w) : ovr L h u = w := by simp [ovr, hu]

lemma lookup_some_of_mem {D R : Type} [DecidableEq D] (L : List (D × R)) (u : D)
    (hu : u ∈ L.map Prod.fst) : ∃ w, L.lookup u = some w := by
  have : (L.lookup u).isSome := by
    rw [List.lookup_isSome_iff]
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact ⟨p, hp, by simp⟩
  exact Option.isSome_iff_exists.mp this

lemma lookup_none_of_not_mem {D R : Type} [DecidableEq D] (L : List (D × R)) (u : D)
    (hu : u ∉ L.map Prod.fst) : L.lookup u = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  simp only [bne_iff_ne, ne_eq]
  intro e; exact hu (List.mem_map.mpr ⟨p, hp, e.symm⟩)

/-- The invariant linking the analysis table to the simulator state. -/
def InvL (r : X) (y : X) (v : M) (L : List ((X × M) × T)) (s : SimSt X M T) : Prop :=
  (∀ u ∈ L.map Prod.fst, u ∈ s.2.2 ∨ ∃ ct0, s.1 = some ct0 ∧ u = (r, ct0.2.1 - v)) ∧
  (∀ ct0, s.1 = some ct0 → ct0.1 = y ∧
    @List.lookup (X × M) T instBEqOfDecidableEq (r, ct0.2.1 - v) L = some ct0.2.2) ∧
  (∀ p ∈ s.2.2, p.1 ≠ r → p ∈ L.map Prod.fst)

/-- Key step: a decryption query on which the real decryption and the extractor differ
is a correct guess of an unrevealed value. -/
lemma decDiff_key (P : TDP X) (hP : P.Correct) (g : P.G) (r : X) (G : X → M) (v : M)
    (ρ : M → T) (L : List ((X × M) × T)) (h : X × M → T) (s : SimSt X M T) (ct : X × M × T)
    (hnr : noR r s) (hI : InvL r (P.f (P.key g) r) v L s)
    (hd : decDiff P (P.key g) (P.td g) (Function.update G r v) (ovr L h) G
      (rowUpd (ovr L h) r ρ) s (.dec ct)) :
    (P.inv (P.td g) ct.1, ct.2.1 - Function.update G r v (P.inv (P.td g) ct.1)) ∉ L.map Prod.fst ∧
      ovr L h (P.inv (P.td g) ct.1, ct.2.1 - Function.update G r v (P.inv (P.td g) ct.1)) =
        ct.2.2 := by
  obtain ⟨s1, LG, LH⟩ := s
  set k := P.key g
  set t := P.td g
  set ρa := P.inv t ct.1
  set G' := Function.update G r v
  set x := ct.2.1 - G' ρa
  set h' := ovr L h
  simp only [decDiff] at hd
  have hs1 : s1 ≠ some ct := by intro e; simp [e] at hd
  simp only [hs1, if_false] at hd
  have hfa : P.f k ρa = ct.1 := tdp_surj hP g ct.1
  have hbr : brDec P t G' h' ct = if h' (ρa, x) = ct.2.2 then some x else none := rfl
  rw [hbr] at hd
  cases hf : LH.find? (fun p => decide (P.f k p.1 = ct.1 ∧ G p.1 + p.2 = ct.2.1 ∧
      rowUpd h' r ρ p = ct.2.2)) with
  | some p =>
    exfalso
    have hpm : p ∈ LH := List.mem_of_find?_eq_some hf
    have hpp := List.find?_some hf
    simp only [decide_eq_true_eq] at hpp
    obtain ⟨h1, h2, h3⟩ := hpp
    have hpr : p.1 ≠ r := hnr.2 p hpm
    have hρ : ρa = p.1 := by simp only [ρa, t, ← h1]; exact hP g p.1
    have hx : x = p.2 := by
      simp only [x, G', hρ, Function.update_of_ne hpr, ← h2]; abel
    rw [rowUpd_of_ne _ _ _ _ hpr] at h3
    have : (ρa, x) = p := by rw [hρ, hx]
    simp only [extr, hf, Option.map_some] at hd
    rw [this, if_pos h3] at hd
    exact hd (by rw [hx])
  | none =>
    simp only [extr, hf, Option.map_none] at hd
    have hval : h' (ρa, x) = ct.2.2 := by
      by_contra hne; simp [hne] at hd
    refine ⟨?_, hval⟩
    intro hmem
    rcases hI.1 _ hmem with hL | ⟨ct0, hc0, hu⟩
    · have hr : ρa ≠ r := hnr.2 _ hL
      rw [List.find?_eq_none] at hf
      apply hf _ hL
      simp only [decide_eq_true_eq]
      refine ⟨hfa, ?_, ?_⟩
      · simp only [x, G', Function.update_of_ne hr]; abel
      · rw [rowUpd_of_ne _ _ _ _ hr]; exact hval
    · simp only [Prod.mk.injEq] at hu
      obtain ⟨hρr, hxv⟩ := hu
      obtain ⟨hy, hlk⟩ := hI.2.1 ct0 hc0
      apply hs1
      simp only at hc0
      rw [hc0]
      congr 1
      have hG' : G' ρa = v := by simp [G', hρr]
      have e2 : ct.2.1 = ct0.2.1 := by
        have : ct.2.1 - v = ct0.2.1 - v := by rw [← hxv]; simp [x, hG']
        simpa using this
      have e3 : ct.2.2 = ct0.2.2 := by
        rw [← hval, hρr, hxv]
        exact ovr_of_some L h _ _ hlk
      have e1 : ct.1 = ct0.1 := by rw [hy, ← hfa, hρr]
      obtain ⟨c1, c2, c3⟩ := ct
      obtain ⟨d1, d2, d3⟩ := ct0
      simp only at e1 e2 e3
      rw [e1, e2, e3]

end CCA2

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

section CCA3

variable {X M T : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
  [DecidableEq M] [Fintype T] [DecidableEq T]

section Eqs
variable (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (y : X) (v : M) (ψ : M → T)
  (b : Bool) (s : Option (X × M × T)) (LG : List X) (LH : List (X × M))

lemma ccaMid_g (x : X) : ccaMid P k G H y v ψ b (s, LG, LH) (.g x) =
    (.gv (G x), (s, LG ++ [x], LH)) := by cases s <;> rfl
lemma ccaMid_h (r x) : ccaMid P k G H y v ψ b (s, LG, LH) (.h r x) =
    (.hv (H (r, x)), (s, LG, LH ++ [(r, x)])) := by cases s <;> rfl
lemma ccaMid_dec (ct) : ccaMid P k G H y v ψ b (s, LG, LH) (.dec ct) =
    (.pt (if s = some ct then none else extr P k G H LH ct), (s, LG, LH)) := by cases s <;> rfl
end Eqs

lemma lookup_append_new {D R : Type} [DecidableEq D] (L : List (D × R)) (u : D) (w : R)
    (h : L.lookup u = none) : (L ++ [(u, w)]).lookup u = some w := by
  rw [List.lookup_append, h]; simp

lemma lookup_append_old {D R : Type} [DecidableEq D] (L L' : List (D × R)) (u : D) (w : R)
    (h : L.lookup u = some w) : (L ++ L').lookup u = some w := by
  rw [List.lookup_append, h]; rfl

def MidH (P : TDP X) (g : P.G) (r : X) (G : X → M) (v : M) (ρ : M → T) (b : Bool)
    (h : X × M → T) : SimSt X M T → DQ X M T → DA X M T × SimSt X M T :=
  ccaMid P (P.key g) G (rowUpd h r ρ) (P.f (P.key g) r) v (fun m => h (r, m)) b

def badH (P : TDP X) (g : P.G) (r : X) (G : X → M) (v : M) (ρ : M → T)
    (h : X × M → T) : SimSt X M T → DQ X M T → Prop :=
  fun s q => noR r s ∧ decDiff P (P.key g) (P.td g) (Function.update G r v) h G (rowUpd h r ρ) s q

lemma numQ_query_false {Q R α : Type} (p : Q → Bool) (x : Q) (k : R → OComp Q R α) (n : ℕ)
    (hx : p x = false) (h : (OComp.query x k).NumQ p n) : ∀ a, (k a).NumQ p n := by
  simp only [OComp.NumQ, hx] at h; exact h

theorem decfail (P : TDP X) (hP : P.Correct) (g : P.G) (r : X) (G : X → M) (v : M)
    (ρ : M → T) (b : Bool) (c : OComp (DQ X M T) (DA X M T) Bool) :
    ∀ n L s, c.NumQ DQ.isDec n → InvL r (P.f (P.key g) r) v L s →
      prob (fun h : X × M → T => OComp.hitsBad (MidH P g r G v ρ b (ovr L h))
        (badH P g r G v ρ (ovr L h)) c s) ≤ n / Fintype.card T := by
  set y := P.f (P.key g) r
  have hpos : ∀ n : ℕ, (0 : ℝ) ≤ n / Fintype.card T := fun n => by positivity
  induction c with
  | ret a =>
    intro n L s _ _
    refine le_trans (le_of_eq ?_) (hpos n)
    rw [prob_eq_sum]; simp [OComp.hitsBad, ind_of_not]
  | query q k' ih =>
    intro n L s hn hI
    rcases isEmpty_or_nonempty (X × M → T) with hE | hE
    · refine le_trans (le_of_eq ?_) (hpos n); rw [prob_eq_sum]; simp
    obtain ⟨h0⟩ := hE
    by_cases hnr : noR r s
    swap
    · refine le_trans (le_of_eq ?_) (hpos n)
      rw [prob_eq_sum]
      rw [Finset.sum_eq_zero]
      · simp
      · intro h _
        apply ind_of_not
        intro hh
        exact hnr (noR_of_hits _ (noR r) _ (mid_noR_step _ _ _ _ _ _ _ _ r) _ s hh)
    obtain ⟨s1, LG, LH⟩ := s
    cases q with
    | chal m₀ m₁ =>
      have hn' := numQ_query_false _ _ k' n rfl hn
      cases s1 with
      | some ct0 =>
        have he : ∀ h : X × M → T, OComp.hitsBad (MidH P g r G v ρ b (ovr L h))
            (badH P g r G v ρ (ovr L h)) (.query (.chal m₀ m₁) k') (some ct0, LG, LH) ↔
            OComp.hitsBad (MidH P g r G v ρ b (ovr L h)) (badH P g r G v ρ (ovr L h))
              (k' (.ct none)) (some ct0, LG, LH) := by
          intro h
          simp only [OComp.hitsBad, MidH, ccaMid, badH, decDiff, and_false, false_or]
        rw [prob_congr he]
        exact ih _ n L _ (hn' _) hI
      | none =>
        set mb := if b then m₁ else m₀
        set u : X × M := (r, mb)
        have hu : u ∉ L.map Prod.fst := by
          intro hm
          rcases hI.1 u hm with h1 | ⟨ct0, h1, _⟩
          · exact hnr.2 u h1 rfl
          · simp at h1
        have hlu := lookup_none_of_not_mem L u hu
        let Gf : (X × M → T) → T → Prop := fun h w =>
          OComp.hitsBad (MidH P g r G v ρ b (ovr (L ++ [(u, w)]) h))
            (badH P g r G v ρ (ovr (L ++ [(u, w)]) h)) (k' (.ct (some (y, v + mb, w))))
            (some (y, v + mb, w), LG, LH)
        have he : ∀ h : X × M → T, OComp.hitsBad (MidH P g r G v ρ b (ovr L h))
            (badH P g r G v ρ (ovr L h)) (.query (.chal m₀ m₁) k') (none, LG, LH) ↔ Gf h (h u) := by
          intro h
          have h1 : ovr L h u = h u := ovr_of_none L h u hlu
          have h2 : ovr L h = ovr (L ++ [(u, h u)]) h := (ovr_append_of_none L h u hlu).symm
          simp only [OComp.hitsBad, MidH, ccaMid, badH, decDiff, and_false, false_or, Gf]
          rw [show (ovr L h (r, mb)) = h u from h1, h2]
        rw [prob_congr he]
        rw [prob_split (I := X × M) (R := T) u Gf (fun h w a => by
          simp only [Gf]; rw [ovr_update_of_mem])]
        apply avg_le _ _ (hpos n)
        intro w
        apply ih _ n _ _ (hn' _)
        -- invariant
        refine ⟨?_, ?_, ?_⟩
        · intro u' hm
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hm
          rcases hm with hm | rfl
          · rcases hI.1 u' hm with h1 | ⟨ct0, h1, _⟩
            · exact Or.inl h1
            · simp at h1
          · right; exact ⟨_, rfl, by simp [u]⟩
        · intro ct0 hc0
          simp only [Option.some.injEq] at hc0
          subst hc0
          refine ⟨rfl, ?_⟩
          simp only [add_sub_cancel_left]
          exact lookup_append_new L u w hlu
        · intro p hp hpr
          have := hI.2.2 p hp hpr
          simp only [List.map_append, List.mem_append]; exact Or.inl this
    | g x =>
      have hn' := numQ_query_false _ _ k' n rfl hn
      have he : ∀ h : X × M → T, OComp.hitsBad (MidH P g r G v ρ b (ovr L h))
          (badH P g r G v ρ (ovr L h)) (.query (.g x) k') (s1, LG, LH) ↔
          OComp.hitsBad (MidH P g r G v ρ b (ovr L h)) (badH P g r G v ρ (ovr L h))
            (k' (.gv (G x))) (s1, LG ++ [x], LH) := by
        intro h
        simp only [OComp.hitsBad, MidH, ccaMid_g, badH, decDiff, and_false, false_or]
      rw [prob_congr he]
      exact ih _ n L _ (hn' _) ⟨hI.1, hI.2.1, hI.2.2⟩
    | h r' x =>
      have hn' := numQ_query_false _ _ k' n rfl hn
      have hInv' : ∀ L', (∀ u ∈ L.map Prod.fst, u ∈ L'.map Prod.fst) →
          (∀ ct0, s1 = some ct0 → @List.lookup (X × M) T instBEqOfDecidableEq (r, ct0.2.1 - v) L'
            = some ct0.2.2) →
          (∀ u ∈ L'.map Prod.fst, u ∈ L.map Prod.fst ∨ u = (r', x)) →
          ((r', x).1 ≠ r → (r', x) ∈ L'.map Prod.fst) →
          InvL r y v L' (s1, LG, LH ++ [(r', x)]) := by
        intro L' hsub hlk hnew hx
        refine ⟨?_, ?_, ?_⟩
        · intro u hm
          rcases hnew u hm with hm | rfl
          · rcases hI.1 u hm with h1 | h1
            · exact Or.inl (by simp [h1])
            · exact Or.inr h1
          · exact Or.inl (by simp)
        · intro ct0 hc0
          exact ⟨(hI.2.1 ct0 hc0).1, hlk ct0 hc0⟩
        · intro p hp hpr
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hsub _ (hI.2.2 p hp hpr)
          · exact hx hpr
      by_cases hr : r' = r
      · subst hr
        have he : ∀ h : X × M → T, OComp.hitsBad (MidH P g r' G v ρ b (ovr L h))
            (badH P g r' G v ρ (ovr L h)) (.query (.h r' x) k') (s1, LG, LH) ↔
            OComp.hitsBad (MidH P g r' G v ρ b (ovr L h)) (badH P g r' G v ρ (ovr L h))
              (k' (.hv (ρ x))) (s1, LG, LH ++ [(r', x)]) := by
          intro h
          simp only [OComp.hitsBad, MidH, ccaMid_h, badH, decDiff, and_false, false_or, rowUpd,
            if_true]
        rw [prob_congr he]
        exact ih _ n L _ (hn' _) (hInv' L (fun u hu => hu) (fun ct0 hc0 => (hI.2.1 ct0 hc0).2)
          (fun u hu => Or.inl hu) (fun h => absurd rfl h))
      · set u : X × M := (r', x)
        have hrow : ∀ h : X × M → T, rowUpd h r ρ u = h u := fun h => rowUpd_of_ne _ _ _ _ hr
        by_cases hk : u ∈ L.map Prod.fst
        · obtain ⟨w0, hw0⟩ := lookup_some_of_mem L u hk
          have he : ∀ h : X × M → T, OComp.hitsBad (MidH P g r G v ρ b (ovr L h))
              (badH P g r G v ρ (ovr L h)) (.query (.h r' x) k') (s1, LG, LH) ↔
              OComp.hitsBad (MidH P g r G v ρ b (ovr L h)) (badH P g r G v ρ (ovr L h))
                (k' (.hv w0)) (s1, LG, LH ++ [(r', x)]) := by
            intro h
            simp only [OComp.hitsBad, MidH, ccaMid_h, badH, decDiff, and_false, false_or]
            rw [show rowUpd (ovr L h) r ρ (r', x) = w0 by rw [hrow]; exact ovr_of_some L h u w0 hw0]
          rw [prob_congr he]
          exact ih _ n L _ (hn' _) (hInv' L (fun u hu => hu) (fun ct0 hc0 => (hI.2.1 ct0 hc0).2)
            (fun u hu => Or.inl hu) (fun _ => hk))
        · have hlu := lookup_none_of_not_mem L u hk
          let Gf : (X × M → T) → T → Prop := fun h w =>
            OComp.hitsBad (MidH P g r G v ρ b (ovr (L ++ [(u, w)]) h))
              (badH P g r G v ρ (ovr (L ++ [(u, w)]) h)) (k' (.hv w))
              (s1, LG, LH ++ [(r', x)])
          have he : ∀ h : X × M → T, OComp.hitsBad (MidH P g r G v ρ b (ovr L h))
              (badH P g r G v ρ (ovr L h)) (.query (.h r' x) k') (s1, LG, LH) ↔ Gf h (h u) := by
            intro h
            have h1 : ovr L h u = h u := ovr_of_none L h u hlu
            have h2 : ovr L h = ovr (L ++ [(u, h u)]) h := (ovr_append_of_none L h u hlu).symm
            simp only [OComp.hitsBad, MidH, ccaMid_h, badH, decDiff, and_false, false_or, Gf]
            rw [show rowUpd (ovr L h) r ρ (r', x) = h u by rw [hrow]; exact h1, h2]
          rw [prob_congr he]
          rw [prob_split (I := X × M) (R := T) u Gf (fun h w a => by
            simp only [Gf]; rw [ovr_update_of_mem])]
          apply avg_le _ _ (hpos n)
          intro w
          apply ih _ n _ _ (hn' _)
          apply hInv'
          · intro u' hu'; simp [hu']
          · intro ct0 hc0
            exact lookup_append_old L _ _ _ (hI.2.1 ct0 hc0).2
          · intro u' hu'
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton] at hu'
            exact hu'
          · intro _; simp [u]
    | dec ct =>
      simp only [OComp.NumQ, DQ.isDec, if_true] at hn
      obtain ⟨hn0, hn'⟩ := hn
      set u0 : X × M := (P.inv (P.td g) ct.1, ct.2.1 - Function.update G r v (P.inv (P.td g) ct.1))
      have hext : ∀ h : X × M → T, extr P (P.key g) G (rowUpd (ovr L h) r ρ) LH ct =
          extr P (P.key g) G (rowUpd (ovr L h0) r ρ) LH ct := by
        intro h
        apply extr_congr
        intro p hp
        by_cases hpr : p.1 = r
        · simp [rowUpd, hpr]
        · rw [rowUpd_of_ne _ _ _ _ hpr, rowUpd_of_ne _ _ _ _ hpr]
          obtain ⟨w, hw⟩ := lookup_some_of_mem L p (hI.2.2 p hp hpr)
          rw [ovr_of_some L h p w hw, ovr_of_some L h0 p w hw]
      set a0 : DA X M T := .pt (if s1 = some ct then none else
        extr P (P.key g) G (rowUpd (ovr L h0) r ρ) LH ct)
      have he : ∀ h : X × M → T, OComp.hitsBad (MidH P g r G v ρ b (ovr L h))
          (badH P g r G v ρ (ovr L h)) (.query (.dec ct) k') (s1, LG, LH) →
          h u0 = ct.2.2 ∨ OComp.hitsBad (MidH P g r G v ρ b (ovr L h))
            (badH P g r G v ρ (ovr L h)) (k' a0) (s1, LG, LH) := by
        intro h hh
        simp only [OComp.hitsBad, MidH, ccaMid_dec] at hh
        rcases hh with hh | hh
        · left
          obtain ⟨_, hd⟩ := hh
          obtain ⟨hk, hv⟩ := decDiff_key P hP g r G v ρ L h _ ct hnr hI hd
          rw [ovr_of_none L h _ (lookup_none_of_not_mem L _ hk)] at hv
          exact hv
        · right
          simp only [a0, ← hext h]
          exact hh
      refine le_trans (prob_mono he) (le_trans (prob_or_le _ _) ?_)
      have h1 := prob_point (I := X × M) (R := T) u0 ct.2.2
      have h2 := ih a0 (n - 1) L (s1, LG, LH) (hn' a0) hI
      have : (1 : ℝ) / Fintype.card T + ((n - 1 : ℕ) : ℝ) / Fintype.card T = n / Fintype.card T := by
        rw [← add_div, Nat.cast_sub (by omega)]; ring_nf
      linarith

end CCA3

end CityROM

namespace CityROM

open Classical

set_option linter.unusedSectionVars false

lemma prob_prod_abs_le' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (E1 : α × β → Prop) (E2 B : α × γ → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ a, |prob (fun b => E1 (a, b)) - prob (fun c => E2 (a, c))| ≤
      prob (fun c => B (a, c)) + ε) :
    |prob E1 - prob E2| ≤ prob B + ε := by
  rw [prob_prod E1, prob_prod E2, prob_prod B, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    Nat.abs_cast]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · simp only [h0, Nat.cast_zero, div_zero, zero_add]; exact hε
  · rw [div_le_iff₀ (by exact_mod_cast h0), add_mul, div_mul_cancel₀ _ (by positivity)]
    calc _ ≤ ∑ a, |prob (fun b => E1 (a, b)) - prob (fun c => E2 (a, c))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, (prob (fun c => B (a, c)) + ε) := Finset.sum_le_sum fun a _ => h a
      _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm]

section CCA4

variable {X M T : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
  [DecidableEq M] [Fintype T] [DecidableEq T]

lemma cca_inner (P : TDP X) (hP : P.Correct) (g : P.G) (r : X) (b : Bool)
    (c : OComp (DQ X M T) (DA X M T) Bool) (qD : ℕ) (hc : c.NumQ DQ.isDec qD) :
    |prob (fun GH : (X → M) × (X × M → T) =>
        (c.run (ccaO P (P.key g) (P.td g) GH.1 GH.2 r b) none).1 = true) -
      prob (fun s : (X → M) × (X × M → T) × M × T =>
        (c.run (ccaSimO P (P.key g) s.1 s.2.1 (P.f (P.key g) r) s.2.2.1 s.2.2.2)
          (none, [], [])).1 = true)| ≤
    prob (fun s : (X → M) × (X × M → T) × M × T =>
        ¬ noR r (c.run (ccaSimO P (P.key g) s.1 s.2.1 (P.f (P.key g) r) s.2.2.1 s.2.2.2)
          (none, [], [])).2) + (qD : ℝ) / Fintype.card T := by
  set k := P.key g
  set t := P.td g
  set y := P.f k r
  let F : (X → M) → (X × M → T) → M → (M → T) → Prop := fun G H v ψ =>
    (c.run (ccaReal P t G H y v ψ b) none).1 = true
  -- reprogramming
  have hR : prob (fun GH : (X → M) × (X × M → T) =>
        (c.run (ccaO P k t GH.1 GH.2 r b) none).1 = true) =
      prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        F (Function.update w.1 r w.2.2.1) (rowUpd w.2.1 r w.2.2.2) w.2.2.1 w.2.2.2) := by
    simp only [ccaO_eq]
    have s1 : prob (fun GH : (X → M) × (X × M → T) => F GH.1 GH.2 (GH.1 r) (fun m => GH.2 (r, m)))
        = prob (fun p : (X → M) × ((M → T) × (X × M → T)) =>
            F p.1 (rowUpd p.2.2 r p.2.1) (p.1 r) p.2.1) :=
      prob_prod_congr _ _ (fun G => prob_reprog_row r (fun H ψ => F G H (G r) ψ))
    have s2 : prob (fun p : (X → M) × ((M → T) × (X × M → T)) =>
            F p.1 (rowUpd p.2.2 r p.2.1) (p.1 r) p.2.1) =
        prob (fun p : ((M → T) × (X × M → T)) × (X → M) =>
            F p.2 (rowUpd p.1.2 r p.1.1) (p.2 r) p.1.1) :=
      (prob_equiv (Equiv.prodComm _ _) _).symm
    have s3 : prob (fun p : ((M → T) × (X × M → T)) × (X → M) =>
            F p.2 (rowUpd p.1.2 r p.1.1) (p.2 r) p.1.1) =
        prob (fun p : ((M → T) × (X × M → T)) × (M × (X → M)) =>
            F (Function.update p.2.2 r p.2.1) (rowUpd p.1.2 r p.1.1) p.2.1 p.1.1) :=
      prob_prod_congr _ _ (fun ψH => prob_reprog r (fun G v => F G (rowUpd ψH.2 r ψH.1) v ψH.1))
    let e : (X → M) × (X × M → T) × M × (M → T) ≃ ((M → T) × (X × M → T)) × (M × (X → M)) :=
      { toFun := fun w => ((w.2.2.2, w.2.1), (w.2.2.1, w.1))
        invFun := fun p => (p.2.2, p.1.2, p.2.1, p.1.1)
        left_inv := fun w => rfl
        right_inv := fun p => rfl }
    have s4 := prob_equiv e (fun p : ((M → T) × (X × M → T)) × (M × (X → M)) =>
            F (Function.update p.2.2 r p.2.1) (rowUpd p.1.2 r p.1.1) p.2.1 p.1.1)
    rw [s1, s2, s3, ← s4]
    rfl
  -- mid to sim
  have hM : ∀ E : Bool × SimSt X M T → Prop,
      prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        E (c.run (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b) (none, [], []))) =
      prob (fun s : (X → M) × (X × M → T) × M × T =>
        E (c.run (ccaSimO P k s.1 s.2.1 y s.2.2.1 s.2.2.2) (none, [], []))) := by
    intro E
    have a1 := prob_equiv (Equiv.prodAssoc (X → M) (X × M → T) (M × (M → T)))
      (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        E (c.run (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b) (none, [], [])))
    have a2 := prob_equiv (Equiv.prodAssoc (X → M) (X × M → T) (M × T))
      (fun s : (X → M) × (X × M → T) × M × T =>
        E (c.run (ccaSimO P k s.1 s.2.1 y s.2.2.1 s.2.2.2) (none, [], [])))
    rw [← a1, ← a2]
    exact prob_prod_congr _ _ (fun GH => mid_sim P k GH.1 GH.2 y b E c [] [])
  -- identical until bad
  let badM : (X → M) × (X × M → T) × M × (M → T) → SimSt X M T → DQ X M T → Prop := fun w s q =>
    askR r q ∨ (noR r s ∧ decDiff P k t (Function.update w.1 r w.2.2.1) (rowUpd w.2.1 r w.2.2.2)
      w.1 w.2.1 s q)
  have hU : |prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        F (Function.update w.1 r w.2.2.1) (rowUpd w.2.1 r w.2.2.2) w.2.2.1 w.2.2.2) -
      prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        (c.run (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b) (none, [], [])).1 = true)| ≤
      prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        OComp.hitsBad (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b) (badM w) c (none, [], [])) := by
    apply prob_abs_sub_le
    intro w
    by_cases hb : OComp.hitsBad (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b) (badM w) c (none, [], [])
    · exact Or.inr hb
    · left
      have := real_mid P k t w.1 w.2.1 y r w.2.2.1 w.2.2.2 b c (none, [], [])
        ⟨by simp, by simp⟩ hb
      simp only [F]
      rw [this]
  -- split the bad event
  have hB : prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        OComp.hitsBad (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b) (badM w) c (none, [], [])) ≤
      prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        ¬ noR r (c.run (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b) (none, [], [])).2) +
      prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        OComp.hitsBad (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b)
          (fun s q => noR r s ∧ decDiff P k t (Function.update w.1 r w.2.2.1)
            (rowUpd w.2.1 r w.2.2.2) w.1 w.2.1 s q) c (none, [], [])) := by
    refine le_trans (prob_mono ?_) (prob_or_le _ _)
    intro w hw
    rcases OComp.hitsBad_or _ _ _ c _ hw with h | h
    · exact Or.inl ((mid_log P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b r c (none, [], [])).2 h)
    · exact Or.inr h
  -- the decryption-failure bound
  have hD : prob (fun w : (X → M) × (X × M → T) × M × (M → T) =>
        OComp.hitsBad (ccaMid P k w.1 w.2.1 y w.2.2.1 w.2.2.2 b)
          (fun s q => noR r s ∧ decDiff P k t (Function.update w.1 r w.2.2.1)
            (rowUpd w.2.1 r w.2.2.2) w.1 w.2.1 s q) c (none, [], [])) ≤
      (qD : ℝ) / Fintype.card T := by
    let e : ((X → M) × M) × ((M → T) × (X × M → T)) ≃ (X → M) × (X × M → T) × M × (M → T) :=
      { toFun := fun p => (p.1.1, p.2.2, p.1.2, p.2.1)
        invFun := fun w => ((w.1, w.2.2.1), (w.2.2.2, w.2.1))
        left_inv := fun p => rfl
        right_inv := fun w => rfl }
    rw [← prob_equiv e]
    apply prob_prod_le _ _ (by positivity)
    intro Gv
    let E2 : (M → T) × (X × M → T) → Prop := fun p =>
      OComp.hitsBad (MidH P g r Gv.1 Gv.2 p.1 b p.2) (badH P g r Gv.1 Gv.2 p.1 p.2) c (none, [], [])
    have hsw : ∀ p : (M → T) × (X × M → T),
        OComp.hitsBad (ccaMid P k Gv.1 p.2 y Gv.2 p.1 b)
          (fun s q => noR r s ∧ decDiff P k t (Function.update Gv.1 r Gv.2)
            (rowUpd p.2 r p.1) Gv.1 p.2 s q) c (none, [], []) ↔
        E2 (Function.Involutive.toPerm _ (rowSwap_invol (M := M) (T := T) r) p) := by
      intro p
      simp only [E2, Function.Involutive.coe_toPerm, rowSwap, MidH, rowUpd_rowUpd,
        rowUpd_self, rowUpd_row]
      unfold badH
      simp only [rowUpd_rowUpd, rowUpd_self]
      exact Iff.rfl
    simp only [e, Equiv.coe_fn_mk]
    rw [prob_congr hsw, prob_equiv]
    apply prob_prod_le _ _ (by positivity)
    intro ρ
    have := decfail P hP g r Gv.1 Gv.2 ρ b c qD [] (none, [], []) hc
      ⟨by simp, by simp, by simp⟩
    simp only [ovr_nil] at this
    exact this
  -- assemble
  have hM1 := hM (fun o => o.1 = true)
  have hM2 := hM (fun o => ¬ noR r o.2)
  rw [hR, ← hM1, ← hM2]
  linarith [hU, hB, hD]

end CCA4

end CityROM

namespace CityROM

open Classical

section CCA5

variable {X M T : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
  [DecidableEq M] [Fintype T] [DecidableEq T]

theorem br_cca_proof (P : TDP X) (hP : P.Correct) (qD : ℕ)
    (A : OAdv P.K (DQ X M T) (DA X M T) Bool) (hA : A.NumQ DQ.isDec qD) :
    advCCA P A ≤ 2 * advOW P (ccaRed P A) + 2 * (qD : ℝ) / Fintype.card T := by
  let SIM : A.Ω × P.G × X × ((X → M) × (X × M → T) × M × T) → Prop := fun w =>
    ((A.comp w.1 (P.key w.2.1)).run (ccaSimO P (P.key w.2.1) w.2.2.2.1 w.2.2.2.2.1
      (P.f (P.key w.2.1) w.2.2.1) w.2.2.2.2.2.1 w.2.2.2.2.2.2) (none, [], [])).1 = true
  let BAD : A.Ω × P.G × X × ((X → M) × (X × M → T) × M × T) → Prop := fun w =>
    ¬ noR w.2.2.1 ((A.comp w.1 (P.key w.2.1)).run (ccaSimO P (P.key w.2.1) w.2.2.2.1 w.2.2.2.2.1
      (P.f (P.key w.2.1) w.2.2.1) w.2.2.2.2.2.1 w.2.2.2.2.2.2) (none, [], [])).2
  have hq : (0 : ℝ) ≤ (qD : ℝ) / Fintype.card T := by positivity
  have hb : ∀ b, |prob (fun w => ccaOut P A b w = true) - prob SIM| ≤
      prob BAD + (qD : ℝ) / Fintype.card T := by
    intro b
    apply prob_prod_abs_le' _ _ _ _ hq; intro ω
    apply prob_prod_abs_le' _ _ _ _ hq; intro g
    apply prob_prod_abs_le' _ _ _ _ hq; intro r
    exact cca_inner P hP g r b (A.comp ω (P.key g)) qD (hA ω (P.key g))
  have hbad : prob BAD ≤ advOW P (ccaRed P A) := by
    unfold advOW
    let e : (A.Ω × (X → M) × (X × M → T) × M × T) × P.G × X ≃
        A.Ω × P.G × X × ((X → M) × (X × M → T) × M × T) :=
      { toFun := fun u => (u.1.1, u.2.1, u.2.2, u.1.2)
        invFun := fun w => ((w.1, w.2.2.2), w.2.1, w.2.2.1)
        left_inv := fun u => rfl
        right_inv := fun w => rfl }
    rw [← prob_equiv e]
    apply prob_mono
    rintro ⟨⟨ω, G, H, c, τ⟩, g, x⟩ hx
    simp only [BAD, e, Equiv.coe_fn_mk] at hx
    simp only [ccaRed]
    set st := ((A.comp ω (P.key g)).run (ccaSimO P (P.key g) G H (P.f (P.key g) x) c τ)
      (none, [], [])).2
    have hmem : x ∈ st.2.1 ++ st.2.2.map Prod.fst := by
      simp only [noR, not_and_or, not_not, not_forall] at hx
      rcases hx with hx | ⟨p, hp, hpx⟩
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, by simpa using hpx⟩)
    cases hf : (st.2.1 ++ st.2.2.map Prod.fst).find?
        (fun r => decide (P.f (P.key g) r = P.f (P.key g) x)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (by simp) (hf x hmem)
    | some r' =>
      have := List.find?_some hf
      simpa using this
  unfold advCCA
  have := abs_sub_le_two (hb false) (hb true)
  have e2 : 2 * (qD : ℝ) / Fintype.card T = 2 * ((qD : ℝ) / Fintype.card T) := by ring
  rw [e2]
  linarith

end CCA5

end CityROM

open CityROM in
theorem solution {X M T : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
    [DecidableEq M] [Fintype T] [DecidableEq T] (P : TDP X) (hP : P.Correct) (qD : ℕ)
    (A : OAdv P.K (DQ X M T) (DA X M T) Bool) (hA : A.NumQ DQ.isDec qD) :
    advCCA P A ≤ 2 * advOW P (ccaRed P A) + 2 * (qD : ℝ) / Fintype.card T :=
  br_cca_proof P hP qD A hA
