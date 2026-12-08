-- Prove2me | solution 1 for CityROM.lazy_eager
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:33.203204+00:00
-- url     : https://prove2.me/submissions/078932d2-b4e4-479b-8883-35c59db5316b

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

open CityROM in
theorem solution {D R α : Type} [Fintype D] [Fintype R] [DecidableEq D] [Inhabited R]
    (q : ℕ) (c : OComp D R α) (hc : c.Bounded q) (E : α → Prop) :
    prob (fun H : D → R => E (c.eval H)) = prob (fun t : Fin q → R => E (c.lazy t [])) :=
  lazy_eager_proof q c hc E
