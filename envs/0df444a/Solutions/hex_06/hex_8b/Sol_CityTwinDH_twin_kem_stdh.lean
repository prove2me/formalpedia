-- Prove2me | solution 1 for CityTwinDH.twin_kem_stdh
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:46:49.485268+00:00
-- url     : https://prove2.me/submissions/6db58f8b-c75d-4427-a3b6-d9e5e93c4436

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

-- ===== Basic =====
namespace CityTwinDH.PSol

set_option linter.unusedSectionVars false

/-! ## Probability lemmas -/

theorem prob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ w, if E w then (1:ℝ) else 0) / (Fintype.card Ω : ℝ) := by
  rw [prob_eq]; congr 1; simp

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical
  rw [prob_eq]; positivity

theorem prob_mono {Ω : Type*} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ w, E w → E' w) :
    prob E ≤ prob E' := by
  classical
  have h1 : (Finset.univ.filter E).card ≤ (Finset.univ.filter E').card :=
    Finset.card_le_card (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact h w hw)
  rw [prob_eq, prob_eq]
  have h2 : ((Finset.univ.filter E).card : ℝ) ≤ ((Finset.univ.filter E').card : ℝ) := by
    exact_mod_cast h1
  gcongr

theorem prob_congr {Ω : Type*} [Fintype Ω] {E E' : Ω → Prop} (h : ∀ w, E w ↔ E' w) :
    prob E = prob E' :=
  le_antisymm (prob_mono fun w => (h w).1) (prob_mono fun w => (h w).2)

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω' ≃ Ω) (E : Ω → Prop) :
    prob (fun w => E (e w)) = prob E := by
  classical
  rw [prob_eq, prob_eq, Fintype.card_congr e]
  congr 2
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem prob_fst {Ω T : Type*} [Fintype Ω] [Fintype T] [Nonempty T] (E : Ω → Prop) :
    prob (fun w : Ω × T => E w.1) = prob E := by
  classical
  rw [prob_eq, prob_eq]
  have h : (Finset.univ.filter (fun w : Ω × T => E w.1)) =
      (Finset.univ.filter E) ×ˢ (Finset.univ : Finset T) := by
    ext ⟨a, b⟩; simp
  rw [h, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  have ht : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_mul_right _ _ ht]

theorem prob_union {Ω : Type*} [Fintype Ω] (E E' : Ω → Prop) :
    prob (fun w => E w ∨ E' w) ≤ prob E + prob E' := by
  classical
  rw [prob_eq, prob_eq, prob_eq, ← add_div, Finset.filter_or]
  have h : (((Finset.univ.filter E) ∪ (Finset.univ.filter E')).card : ℝ) ≤
      ((Finset.univ.filter E).card : ℝ) + ((Finset.univ.filter E').card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  gcongr

theorem prob_abs_sub_le {Ω : Type*} [Fintype Ω] {E E' B : Ω → Prop}
    (h : ∀ w, (E w ↔ E' w) ∨ B w) : |prob E - prob E'| ≤ prob B := by
  have h1 : prob E ≤ prob E' + prob B :=
    (prob_mono (fun w hw => by rcases h w with h' | h'; exact Or.inl (h'.1 hw); exact Or.inr h')).trans
      (prob_union _ _)
  have h2 : prob E' ≤ prob E + prob B :=
    (prob_mono (fun w hw => by rcases h w with h' | h'; exact Or.inl (h'.2 hw); exact Or.inr h')).trans
      (prob_union _ _)
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem prob_bool {Ω : Type*} [Fintype Ω] (E : Bool × Ω → Prop) :
    prob E = (prob (fun w => E (false, w)) + prob (fun w => E (true, w))) / 2 := by
  classical
  rw [prob_eq_sum, prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.card_prod, Fintype.card_bool]
  push_cast
  ring

theorem prob_fiber_le {Ω R : Type*} [Fintype Ω] [Fintype R] (B : Ω × R → Prop) (n : ℕ)
    (h : ∀ w, ∃ s : Finset R, s.card ≤ n ∧ ∀ r, B (w, r) → r ∈ s) :
    prob B ≤ (n : ℝ) / (Fintype.card R : ℝ) := by
  classical
  rw [prob_eq_sum, Fintype.sum_prod_type]
  have h1 : ∀ w : Ω, (∑ r : R, if B (w, r) then (1:ℝ) else 0) ≤ n := by
    intro w
    obtain ⟨s, hs, hB⟩ := h w
    calc (∑ r : R, if B (w, r) then (1:ℝ) else 0)
        ≤ ∑ r : R, if r ∈ s then (1:ℝ) else 0 := by
          apply Finset.sum_le_sum; intro r _
          by_cases hb : B (w, r)
          · simp [hb, hB r hb]
          · simp only [hb, if_false]; split_ifs <;> norm_num
      _ = (s.card : ℝ) := by simp
      _ ≤ n := by exact_mod_cast hs
  have h2 : (∑ w : Ω, ∑ r : R, if B (w, r) then (1:ℝ) else 0) ≤ Fintype.card Ω * n := by
    calc (∑ w : Ω, ∑ r : R, if B (w, r) then (1:ℝ) else 0)
        ≤ ∑ _w : Ω, (n:ℝ) := Finset.sum_le_sum (fun w _ => h1 w)
      _ = _ := by simp
  rw [Fintype.card_prod]; push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | h0
  · simp only [h0, Nat.cast_zero, zero_mul, div_zero]; positivity
  · have hpos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast h0
    calc _ ≤ ((Fintype.card Ω : ℝ) * n) / ((Fintype.card Ω : ℝ) * Fintype.card R) := by gcongr
      _ = n / Fintype.card R := by rw [mul_div_mul_left _ _ hpos.ne']

theorem prob_le_add {Ω Ω' R : Type*} [Fintype Ω] [Fintype Ω'] [Fintype R] [Nonempty R]
    (e : Ω × R ≃ Ω') (E : Ω → Prop) (E' : Ω' → Prop) (B : Ω × R → Prop) (n : ℕ)
    (h1 : ∀ w r, E w → ¬ B (w, r) → E' (e (w, r)))
    (h2 : ∀ w, ∃ s : Finset R, s.card ≤ n ∧ ∀ r, B (w, r) → r ∈ s) :
    prob E ≤ prob E' + (n : ℝ) / (Fintype.card R : ℝ) := by
  classical
  calc prob E = prob (fun wr : Ω × R => E wr.1) := (prob_fst E).symm
    _ ≤ prob (fun wr : Ω × R => E' (e wr) ∨ B wr) :=
        prob_mono (fun wr hw => by
          by_cases hb : B wr
          · exact Or.inr hb
          · exact Or.inl (h1 wr.1 wr.2 hw hb))
    _ ≤ prob (fun wr : Ω × R => E' (e wr)) + prob B := prob_union _ _
    _ = prob E' + prob B := by rw [prob_equiv e E']
    _ ≤ _ := by gcongr; exact prob_fiber_le B n h2

/-! ## Oracle computations -/

theorem run_bind {Q R α β S : Type} (O : S → Q → R × S) (c : OComp Q R α)
    (f : α → OComp Q R β) (s : S) :
    (c.bind f).run O s = (f (c.run O s).1).run O (c.run O s).2 := by
  induction c generalizing s with
  | ret a => rfl
  | query q k ih => simp only [OComp.bind, OComp.run]; exact ih _ _

/-! ## Exponent arithmetic -/

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

theorem pw_add (x : G) (a b : Zq G) : pw x (a + b) = pw x a * pw x b := by
  unfold pw
  rw [ZMod.val_add, pow_mod_card, pow_add]

theorem pw_mul (x : G) (a b : Zq G) : pw (pw x a) b = pw x (a * b) := by
  unfold pw
  rw [ZMod.val_mul, pow_mod_card, pow_mul]

theorem pw_zero (x : G) : pw x 0 = 1 := by simp [pw]

theorem pw_one_base (a : Zq G) : pw (1 : G) a = 1 := by simp [pw]

theorem pw_mul_base (x y : G) (a : Zq G) : pw (x * y) a = pw x a * pw y a := mul_pow _ _ _

theorem pw_inv_base (x : G) (a : Zq G) : pw x⁻¹ a = (pw x a)⁻¹ := inv_pow _ _

theorem pw_sub (x : G) (a b : Zq G) : pw x (a - b) = pw x a * (pw x b)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← pw_add, sub_add_cancel]

theorem pw_eq_one (hp : (Fintype.card G).Prime) {x : G} (hx : x ≠ 1) {a : Zq G}
    (h : pw x a = 1) : a = 0 := by
  have h1 : orderOf x ∣ a.val := orderOf_dvd_of_pow_eq_one h
  have h2 : orderOf x = Fintype.card G := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_card (x := x)) with h3 | h3
    · exact absurd (orderOf_eq_one_iff.mp h3) hx
    · exact h3
  rw [h2] at h1
  have h4 : a.val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt a)
  exact (ZMod.val_eq_zero a).mp h4

end CityTwinDH.PSol

-- ===== Kem =====
namespace CityTwinDH.PSol

set_option linter.unusedSectionVars false

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

theorem prob_empty {Ω : Type*} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  classical
  rw [prob_eq]; simp

theorem run_query {Q R α S : Type} (O : S → Q → R × S) (q : Q) (k : R → OComp Q R α) (s : S) :
    (OComp.query q k).run O s = (k (O s q).1).run O (O s q).2 := rfl

theorem sim_query_run {Q R Q' R' α S T : Type} (h : S → Q → OComp Q' R' (R × S))
    (O : T → Q' → R' × T) (q : Q) (k : R → OComp Q R α) (s : S) (t : T) :
    (OComp.sim h (.query q k) s).run O t =
      (OComp.sim h (k ((h s q).run O t).1.1) ((h s q).run O t).1.2).run O
        ((h s q).run O t).2 := by
  show ((h s q).bind _).run O t = _
  rw [run_bind]

/-- The patched random oracle of the reductions. -/
def patchH (F : Fam G) {K : Type} (h : G × F.Z → K) (h' : G → K) (sk : F.S) : G × F.Z → K :=
  fun q => if q.2 = F.sh sk q.1 then h' q.1 else h q

def patchCore (F : Fam G) (K : Type) (sk : F.S) :
    (G × F.Z → K) × (G → K) ≃ (G × F.Z → K) × (G → K) where
  toFun p := (patchH F p.1 p.2 sk, fun Yh => p.1 (Yh, F.sh sk Yh))
  invFun p := (fun q => if q.2 = F.sh sk q.1 then p.2 q.1 else p.1 q,
    fun Yh => p.1 (Yh, F.sh sk Yh))
  left_inv := by
    rintro ⟨h, h'⟩
    refine Prod.ext (funext fun q => ?_) (funext fun Yh => ?_)
    · show (if q.2 = F.sh sk q.1 then h (q.1, F.sh sk q.1) else patchH F h h' sk q) = h q
      by_cases hq : q.2 = F.sh sk q.1
      · rw [if_pos hq, ← hq]
      · rw [if_neg hq]; simp [patchH, hq]
    · show patchH F h h' sk (Yh, F.sh sk Yh) = h' Yh
      simp [patchH]
  right_inv := by
    rintro ⟨H, t⟩
    refine Prod.ext (funext fun q => ?_) (funext fun Yh => ?_)
    · show (if q.2 = F.sh sk q.1 then H (q.1, F.sh sk q.1)
        else (if q.2 = F.sh sk q.1 then t q.1 else H q)) = H q
      by_cases hq : q.2 = F.sh sk q.1
      · rw [if_pos hq, ← hq]
      · rw [if_neg hq, if_neg hq]
    · show (if F.sh sk Yh = F.sh sk Yh then t Yh else H (Yh, F.sh sk Yh)) = t Yh
      exact if_pos rfl

def swapEquiv (g : G) (F : Fam G) (K : Type) (Ω : Type) :
    Ω × F.S × Zq G × (G × F.Z → K) × K ≃ Ω × F.S × Zq G × (G × F.Z → K) × K where
  toFun w := (w.1, w.2.1, w.2.2.1,
    Function.update w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)) w.2.2.2.2,
    w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)))
  invFun w := (w.1, w.2.1, w.2.2.1,
    Function.update w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)) w.2.2.2.2,
    w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)))
  left_inv := by rintro ⟨ω, sk, y, H, k⟩; simp
  right_inv := by rintro ⟨ω, sk, y, H, k⟩; simp

def kemEquiv (F : Fam G) (K : Type) (Ω : Type) :
    (Ω × (G × F.Z → K) × (G → K) × K) × F.S × Zq G ≃
      (Ω × F.S × Zq G × (G × F.Z → K) × K) × (G → K) where
  toFun p := ((p.1.1, p.2.1, p.2.2, (patchCore F K p.2.1 (p.1.2.1, p.1.2.2.1)).1, p.1.2.2.2),
    (patchCore F K p.2.1 (p.1.2.1, p.1.2.2.1)).2)
  invFun p := ((p.1.1, ((patchCore F K p.1.2.1).symm (p.1.2.2.2.1, p.2)).1,
    ((patchCore F K p.1.2.1).symm (p.1.2.2.2.1, p.2)).2, p.1.2.2.2.2), p.1.2.1, p.1.2.2.1)
  left_inv := by rintro ⟨⟨ω, h, h', k⟩, sk, y⟩; simp
  right_inv := by rintro ⟨⟨ω, sk, y, H, k⟩, t⟩; simp

section KEM

variable (F : Fam G) (K : Type) [Fintype K]

/-- The KEM oracle instrumented with the "challenge point was hashed" flag. -/
def kemOI (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) :
    (ℕ × ℕ) × Option F.Z → KQ F → Option K × ((ℕ × ℕ) × Option F.Z)
  | ((u, v), f), .inl q =>
    if u < qh then (some (H q), ((u + 1, v),
      if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f))
    else (none, ((u, v), f))
  | ((u, v), f), .inr Yh =>
    if v < qd then (if Yh = Y then none else some (H (Yh, F.sh sk Yh)), ((u, v + 1), f))
    else (none, ((u, v), f))

theorem kemOI_proj (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) {α : Type}
    (c : OComp (KQ F) (Option K) α) (u v : ℕ) (f : Option F.Z) :
    (c.run (kemOI F K H qh qd sk Y) ((u, v), f)).1 =
      (c.run (kemO F K H qh qd sk Y) (u, v)).1 := by
  induction c generalizing u v f with
  | ret a => rfl
  | query q k ih =>
    rcases q with q | Yh
    · by_cases hu : u < qh
      · simp only [OComp.run, kemOI, kemO, hu, if_true]; exact ih _ _ _ _
      · simp only [OComp.run, kemOI, kemO, hu, if_false]; exact ih _ _ _ _
    · by_cases hv : v < qd
      · simp only [OComp.run, kemOI, kemO, hv, if_true]; exact ih _ _ _ _
      · simp only [OComp.run, kemOI, kemO, hv, if_false]; exact ih _ _ _ _

theorem kemOI_flag (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) {α : Type}
    (c : OComp (KQ F) (Option K) α) (u v : ℕ) (f : Option F.Z) :
    ((c.run (kemOI F K H qh qd sk Y) ((u, v), f)).2.2 = f ∨
      (c.run (kemOI F K H qh qd sk Y) ((u, v), f)).2.2 = some (F.sh sk Y)) ∧
    (f ≠ none → (c.run (kemOI F K H qh qd sk Y) ((u, v), f)).2.2 ≠ none) := by
  induction c generalizing u v f with
  | ret a => exact ⟨Or.inl rfl, fun h => h⟩
  | query q k ih =>
    rcases q with q | Yh
    · by_cases hu : u < qh
      · simp only [OComp.run, kemOI, hu, if_true]
        by_cases hc : (decide (q.2 = F.sh sk q.1) && decide (q.1 = Y)) = true
        · have hc' := hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
          obtain ⟨h1, h2⟩ := hc'
          rw [if_pos hc]
          have ih' := ih (some (H q)) (u + 1) v (some q.2)
          refine ⟨Or.inr ?_, fun _ => ih'.2 (by simp)⟩
          rcases ih'.1 with h3 | h3
          · rw [h3, h1, h2]
          · exact h3
        · rw [if_neg hc]; exact ih _ _ _ _
      · simp only [OComp.run, kemOI, hu, if_false]; exact ih _ _ _ _
    · by_cases hv : v < qd
      · simp only [OComp.run, kemOI, hv, if_true]; exact ih _ _ _ _
      · simp only [OComp.run, kemOI, hv, if_false]; exact ih _ _ _ _

theorem kemOI_until_bad (qh qd : ℕ) (sk : F.S) (Y : G) (H H2 : G × F.Z → K)
    (hH : ∀ q, q ≠ (Y, F.sh sk Y) → H2 q = H q) {α : Type}
    (c : OComp (KQ F) (Option K) α) (u v : ℕ) (f : Option F.Z)
    (hn : (c.run (kemOI F K H qh qd sk Y) ((u, v), f)).2.2 = none) :
    c.run (kemOI F K H2 qh qd sk Y) ((u, v), f) =
      c.run (kemOI F K H qh qd sk Y) ((u, v), f) := by
  induction c generalizing u v f with
  | ret a => rfl
  | query q k ih =>
    rcases q with q | Yh
    · by_cases hu : u < qh
      · simp only [OComp.run, kemOI, hu, if_true] at hn ⊢
        by_cases hq : q = (Y, F.sh sk Y)
        · exfalso
          have hc : (decide (q.2 = F.sh sk q.1) && decide (q.1 = Y)) = true := by
            rw [hq]; simp
          rw [if_pos hc] at hn
          exact (kemOI_flag F K H qh qd sk Y _ _ _ _).2 (by simp) hn
        · rw [hH q hq]; exact ih _ _ _ _ hn
      · simp only [OComp.run, kemOI, hu, if_false] at hn ⊢; exact ih _ _ _ _ hn
    · by_cases hv : v < qd
      · simp only [OComp.run, kemOI, hv, if_true] at hn ⊢
        by_cases hY : Yh = Y
        · simp only [if_pos hY] at hn ⊢; exact ih _ _ _ _ hn
        · have e : H2 (Yh, F.sh sk Yh) = H (Yh, F.sh sk Yh) :=
            hH _ (fun h => hY (congrArg Prod.fst h))
          rw [e]; exact ih _ _ _ _ hn
      · simp only [OComp.run, kemOI, hv, if_false] at hn ⊢; exact ih _ _ _ _ hn

theorem sim_kemH (qh qd : ℕ) (h : G × F.Z → K) (h' : G → K) (sk : F.S) (Y : G) {α : Type}
    (c : OComp (KQ F) (Option K) α) (u v : ℕ) (f : Option F.Z) :
    (OComp.sim (kemH F K qh qd h h' Y) c ((u, v), f)).run (stO F qh sk) u =
      (c.run (kemOI F K (patchH F h h' sk) qh qd sk Y) ((u, v), f),
        (c.run (kemOI F K (patchH F h h' sk) qh qd sk Y) ((u, v), f)).2.1.1) := by
  induction c generalizing u v f with
  | ret a => rfl
  | query q k ih =>
    rw [sim_query_run, run_query]
    rcases q with q | Yh
    · by_cases hu : u < qh
      · have step : (kemH F K qh qd h h' Y ((u, v), f) (.inl q)).run (stO F qh sk) u =
            ((some (patchH F h h' sk q), ((u + 1, v),
              if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f)),
              u + 1) := by
          simp [kemH, hu, OComp.run, stO, patchH]
        have step2 : kemOI F K (patchH F h h' sk) qh qd sk Y ((u, v), f) (.inl q) =
            (some (patchH F h h' sk q), ((u + 1, v),
              if decide (q.2 = F.sh sk q.1) && decide (q.1 = Y) then some q.2 else f)) := by
          simp [kemOI, hu]
        rw [step, step2]; exact ih _ _ _ _
      · have step : (kemH F K qh qd h h' Y ((u, v), f) (.inl q)).run (stO F qh sk) u =
            ((none, ((u, v), f)), u) := by
          simp [kemH, hu, OComp.run]
        have step2 : kemOI F K (patchH F h h' sk) qh qd sk Y ((u, v), f) (.inl q) =
            (none, ((u, v), f)) := by
          simp [kemOI, hu]
        rw [step, step2]; exact ih _ _ _ _
    · by_cases hv : v < qd
      · have step : (kemH F K qh qd h h' Y ((u, v), f) (.inr Yh)).run (stO F qh sk) u =
            ((if Yh = Y then none else some (h' Yh), ((u, v + 1), f)), u) := by
          simp [kemH, hv, OComp.run]
        have step2 : kemOI F K (patchH F h h' sk) qh qd sk Y ((u, v), f) (.inr Yh) =
            (if Yh = Y then none else some (h' Yh), ((u, v + 1), f)) := by
          simp [kemOI, hv, patchH]
        rw [step, step2]; exact ih _ _ _ _
      · have step : (kemH F K qh qd h h' Y ((u, v), f) (.inr Yh)).run (stO F qh sk) u =
            ((none, ((u, v), f)), u) := by
          simp [kemH, hv, OComp.run]
        have step2 : kemOI F K (patchH F h h' sk) qh qd sk Y ((u, v), f) (.inr Yh) =
            (none, ((u, v), f)) := by
          simp [kemOI, hv]
        rw [step, step2]; exact ih _ _ _ _

theorem kemRed_out (qh qd : ℕ) (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool) (ω : A.Ω)
    (h : G × F.Z → K) (h' : G → K) (k : K) (sk : F.S) (pk : F.P) (Y : G) :
    (((kemRed F K qh qd A).comp (ω, h, h', k) (pk, Y)).run (stO F qh sk) 0).1 =
      ((A.comp ω (pk, Y, k)).run (kemOI F K (patchH F h h' sk) qh qd sk Y)
        ((0, 0), none)).2.2.getD F.z0 := by
  show (((OComp.sim (kemH F K qh qd h h' Y) (A.comp ω (pk, Y, k)) ((0, 0), none)).bind
    (fun r => .ret (r.2.2.getD F.z0))).run (stO F qh sk) 0).1 = _
  rw [run_bind, sim_kemH]
  rfl

theorem kemOut_true (g : G) (qh qd : ℕ) (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool)
    (ω : A.Ω) (sk : F.S) (y : Zq G) (H : G × F.Z → K) (k : K) :
    kemOut F K g qh qd A true (ω, sk, y, H, k) =
      ((A.comp ω (F.pk sk, pw g y, k)).run (kemO F K H qh qd sk (pw g y)) (0, 0)).1 := rfl

theorem kemOut_false_swap (g : G) (qh qd : ℕ)
    (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool)
    (ω : A.Ω) (sk : F.S) (y : Zq G) (H : G × F.Z → K) (k : K) :
    kemOut F K g qh qd A false (swapEquiv g F K A.Ω (ω, sk, y, H, k)) =
      ((A.comp ω (F.pk sk, pw g y, k)).run
        (kemO F K (Function.update H (pw g y, F.sh sk (pw g y)) k) qh qd sk (pw g y))
        (0, 0)).1 := by
  simp [kemOut, swapEquiv]

theorem kem_generic (g : G) (qh qd : ℕ) (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool) :
    advKEM F K g qh qd A ≤ advStrong g F qh (kemRed F K qh qd A) := by
  rcases isEmpty_or_nonempty K with hK | hK
  · unfold advKEM
    rw [prob_empty, prob_empty]
    rw [sub_zero, abs_zero]
    exact prob_nonneg _
  let Bad : A.Ω × F.S × Zq G × (G × F.Z → K) × K → Prop := fun w =>
    ((A.comp w.1 (F.pk w.2.1, pw g w.2.2.1, w.2.2.2.2)).run
      (kemOI F K w.2.2.2.1 qh qd w.2.1 (pw g w.2.2.1)) ((0, 0), none)).2.2 ≠ none
  have hA : prob (fun w => kemOut F K g qh qd A false w = true) =
      prob (fun w => kemOut F K g qh qd A false (swapEquiv g F K A.Ω w) = true) :=
    (prob_equiv (swapEquiv g F K A.Ω) (fun w => kemOut F K g qh qd A false w = true)).symm
  have hB : ∀ w, (kemOut F K g qh qd A false (swapEquiv g F K A.Ω w) = true ↔
      kemOut F K g qh qd A true w = true) ∨ Bad w := by
    rintro ⟨ω, sk, y, H, k⟩
    by_cases hb : Bad (ω, sk, y, H, k)
    · exact Or.inr hb
    · left
      have hn : ((A.comp ω (F.pk sk, pw g y, k)).run
          (kemOI F K H qh qd sk (pw g y)) ((0, 0), none)).2.2 = none := not_not.mp hb
      rw [kemOut_false_swap, kemOut_true,
        ← kemOI_proj F K _ qh qd sk (pw g y) _ 0 0 none,
        ← kemOI_proj F K H qh qd sk (pw g y) _ 0 0 none,
        kemOI_until_bad F K qh qd sk (pw g y) H _
          (fun q hq => Function.update_of_ne hq _ _) _ 0 0 none hn]
  have hC := prob_abs_sub_le hB
  unfold advKEM
  rw [hA]
  refine hC.trans ?_
  calc prob Bad
      = prob (fun p : (A.Ω × F.S × Zq G × (G × F.Z → K) × K) × (G → K) => Bad p.1) :=
        (prob_fst Bad).symm
    _ = prob (fun w' => Bad (kemEquiv F K A.Ω w').1) :=
        (prob_equiv (kemEquiv F K A.Ω) _).symm
    _ ≤ advStrong g F qh (kemRed F K qh qd A) := by
        unfold advStrong
        apply prob_mono
        rintro ⟨⟨ω, h, h', k⟩, sk, y⟩ hbad
        have hbad' : ((A.comp ω (F.pk sk, pw g y, k)).run
            (kemOI F K (patchH F h h' sk) qh qd sk (pw g y)) ((0, 0), none)).2.2 ≠ none := hbad
        show (((kemRed F K qh qd A).comp (ω, h, h', k) (F.pk sk, pw g y)).run
          (stO F qh sk) 0).1 = F.sh sk (pw g y)
        rw [kemRed_out]
        rcases (kemOI_flag F K (patchH F h h' sk) qh qd sk (pw g y)
          (A.comp ω (F.pk sk, pw g y, k)) 0 0 none).1 with h1 | h1
        · exact absurd h1 hbad'
        · rw [h1]; rfl

end KEM

end CityTwinDH.PSol

-- ===== Final =====
namespace CityTwinDH.PSol

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

theorem twin_kem_stdh (g : G) (K : Type) [Fintype K] (qh qd : ℕ)
    (A : OAdv ((twinFam g).P × G × K) (KQ (twinFam g)) (Option K) Bool) :
    advKEM (twinFam g) K g qh qd A ≤
      advStrong g (twinFam g) qh (kemRed (twinFam g) K qh qd A) :=
  kem_generic (twinFam g) K g qh qd A

end CityTwinDH.PSol

open CityTwinDH in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) (K : Type) [Fintype K] (qh qd : ℕ)
    (A : OAdv ((twinFam g).P × G × K) (KQ (twinFam g)) (Option K) Bool) :
    advKEM (twinFam g) K g qh qd A ≤
      advStrong g (twinFam g) qh (kemRed (twinFam g) K qh qd A) :=
  CityTwinDH.PSol.twin_kem_stdh g K qh qd A
