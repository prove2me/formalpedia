-- Prove2me | solution 1 for CityTwinDH.trapdoor_test
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:46:46.276696+00:00
-- url     : https://prove2.me/submissions/b2ee5c6c-df42-4099-8a9a-8bdf341a8647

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

-- ===== Twin =====
namespace CityTwinDH.PSol

set_option linter.unusedSectionVars false

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ## The trapdoor test -/

theorem tdTest_iff (r x1 x2 : Zq G) (Y Z1 Z2 : G) :
    tdTest r (x2 + r * x1) Y Z1 Z2 = true ↔
      pw (Z1 * (pw Y x1)⁻¹) r = pw Y x2 * Z2⁻¹ := by
  unfold tdTest
  rw [decide_eq_true_iff, pw_add, mul_comm r x1, ← pw_mul Y x1 r, pw_mul_base, pw_inv_base,
    mul_inv_eq_iff_eq_mul, mul_right_comm, eq_mul_inv_iff_mul_eq]

theorem tdX2_eq (g : G) (x1 x2 r : Zq G) : tdX2 g (pw g x1) r (x2 + r * x1) = pw g x2 := by
  unfold tdX2
  rw [pw_add, pw_mul, mul_comm x1 r, mul_inv_cancel_right]

theorem bad_r (hp : (Fintype.card G).Prime) (x1 x2 : Zq G) (Y Z1 Z2 : G) :
    ∃ s : Finset (Zq G), s.card ≤ 1 ∧ ∀ r : Zq G,
      tdTest r (x2 + r * x1) Y Z1 Z2 ≠ twinP x1 x2 Y Z1 Z2 → r ∈ s := by
  classical
  refine ⟨Finset.univ.filter (fun r : Zq G =>
    tdTest r (x2 + r * x1) Y Z1 Z2 ≠ twinP x1 x2 Y Z1 Z2), ?_, fun r hr => by simpa using hr⟩
  rw [Finset.card_le_one]
  intro r hr r' hr'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
  by_cases hP : twinP x1 x2 Y Z1 Z2 = true
  · exfalso
    have h := hP
    unfold twinP at h
    rw [decide_eq_true_iff] at h
    apply hr
    rw [hP, tdTest_iff, h.1, h.2]
    simp [pw_one_base]
  · have hP' : twinP x1 x2 Y Z1 Z2 = false := by simpa using hP
    rw [hP'] at hr hr'
    have h1 : tdTest r (x2 + r * x1) Y Z1 Z2 = true := by simpa using hr
    have h2 : tdTest r' (x2 + r' * x1) Y Z1 Z2 = true := by simpa using hr'
    rw [tdTest_iff] at h1 h2
    by_cases hu : Z1 * (pw Y x1)⁻¹ = 1
    · exfalso
      apply hP
      rw [hu, pw_one_base] at h1
      unfold twinP
      rw [decide_eq_true_iff]
      exact ⟨mul_inv_eq_one.mp hu, (mul_inv_eq_one.mp h1.symm).symm⟩
    · have h3 : pw (Z1 * (pw Y x1)⁻¹) (r - r') = 1 := by
        rw [pw_sub, h1, h2, mul_inv_cancel]
      exact sub_eq_zero.mp (pw_eq_one hp hu h3)

theorem stO_twin (g : G) (qd : ℕ) (x1 x2 : Zq G) (v : ℕ) (q : G × (G × G)) :
    stO (twinFam g) qd (x1, x2) v q =
      if v < qd then (twinP x1 x2 q.1 q.2.1 q.2.2, v + 1) else (false, v) := by
  rcases q with ⟨Y, Z1, Z2⟩
  simp [stO, twinP, Prod.ext_iff]

theorem run_diff (g : G) (hp : (Fintype.card G).Prime) (qd : ℕ) (x1 x2 : Zq G) {α : Type}
    (c : OComp (G × (G × G)) Bool α) (v : ℕ) :
    ∃ s : Finset (Zq G), s.card ≤ qd - v ∧ ∀ r : Zq G,
      c.run (tdO qd r (x2 + r * x1)) v ≠ c.run (stO (twinFam g) qd (x1, x2)) v → r ∈ s := by
  induction c generalizing v with
  | ret a => exact ⟨∅, by simp, fun r h => absurd rfl h⟩
  | query q k ih =>
    by_cases hv : v < qd
    · obtain ⟨s1, hs1, h1⟩ := bad_r hp x1 x2 q.1 q.2.1 q.2.2
      obtain ⟨s2, hs2, h2⟩ := ih (twinP x1 x2 q.1 q.2.1 q.2.2) (v + 1)
      refine ⟨s1 ∪ s2, (Finset.card_union_le _ _).trans (by omega), fun r hr => ?_⟩
      rw [Finset.mem_union]
      by_cases ht : tdTest r (x2 + r * x1) q.1 q.2.1 q.2.2 = twinP x1 x2 q.1 q.2.1 q.2.2
      · right
        apply h2
        have e1 : (OComp.query q k).run (tdO qd r (x2 + r * x1)) v =
            (k (twinP x1 x2 q.1 q.2.1 q.2.2)).run (tdO qd r (x2 + r * x1)) (v + 1) := by
          simp [OComp.run, tdO, hv, ht]
        have e2 : (OComp.query q k).run (stO (twinFam g) qd (x1, x2)) v =
            (k (twinP x1 x2 q.1 q.2.1 q.2.2)).run (stO (twinFam g) qd (x1, x2)) (v + 1) := by
          simp [OComp.run, stO_twin, hv]
        rwa [e1, e2] at hr
      · left
        exact h1 r ht
    · obtain ⟨s2, hs2, h2⟩ := ih false v
      refine ⟨s2, hs2, fun r hr => h2 r ?_⟩
      have e1 : (OComp.query q k).run (tdO qd r (x2 + r * x1)) v =
          (k false).run (tdO qd r (x2 + r * x1)) v := by
        simp [OComp.run, tdO, hv]
      have e2 : (OComp.query q k).run (stO (twinFam g) qd (x1, x2)) v =
          (k false).run (stO (twinFam g) qd (x1, x2)) v := by
        simp [OComp.run, stO_twin, hv]
      rwa [e1, e2] at hr

theorem twinRed_run_eq (g : G) (qd : ℕ) (A : StAdv (twinFam g)) (ω : A.Ω) (r x1 x2 y : Zq G)
    (hB : (A.comp ω ((pw g x1, pw g x2), pw g y)).run (tdO qd r (x2 + r * x1)) 0 =
      (A.comp ω ((pw g x1, pw g x2), pw g y)).run (stO (twinFam g) qd (x1, x2)) 0)
    (hE : ((A.comp ω ((pw g x1, pw g x2), pw g y)).run (stO (twinFam g) qd (x1, x2)) 0).1 =
      (pw (pw g y) x1, pw (pw g y) x2)) :
    (twinRed g qd A).run (ω, r, x2 + r * x1) (pw g x1) (pw g y) = pw g (x1 * y) := by
  have hX : tdX2 g (pw g x1) r (x2 + r * x1) = pw g x2 := tdX2_eq g x1 x2 r
  have hT : tdTest r (x2 + r * x1) (pw g y) (pw (pw g y) x1) (pw (pw g y) x2) = true := by
    rw [tdTest_iff]; simp [pw_one_base]
  simp only [twinRed, hX, hB, hE, hT, if_true]
  rw [pw_mul, mul_comm]

def twinEquiv (Ω : Type) (G : Type) [CommGroup G] [Fintype G] :
    (Ω × (Zq G × Zq G) × Zq G) × Zq G ≃ (Ω × Zq G × Zq G) × Zq G × Zq G where
  toFun p := ((p.1.1, p.2, p.1.2.1.2 + p.2 * p.1.2.1.1), p.1.2.1.1, p.1.2.2)
  invFun p := ((p.1.1, (p.2.1, p.1.2.2 - p.1.2.1 * p.2.1), p.2.2), p.1.2.1)
  left_inv := by rintro ⟨⟨ω, ⟨x1, x2⟩, y⟩, r⟩; simp
  right_inv := by rintro ⟨⟨ω, r, s⟩, x1, y⟩; simp

theorem twin_dh (g : G) (hp : (Fintype.card G).Prime) (qd : ℕ) (A : StAdv (twinFam g)) :
    advStrong g (twinFam g) qd A ≤
      advCDH g (twinRed g qd A) + (qd : ℝ) / (Fintype.card G : ℝ) := by
  have key := prob_le_add (twinEquiv A.Ω G)
    (fun w : A.Ω × (Zq G × Zq G) × Zq G =>
      ((A.comp w.1 ((twinFam g).pk w.2.1, pw g w.2.2)).run (stO (twinFam g) qd w.2.1) 0).1 =
        (twinFam g).sh w.2.1 (pw g w.2.2))
    (fun p : (A.Ω × Zq G × Zq G) × Zq G × Zq G =>
      (twinRed g qd A).run p.1 (pw g p.2.1) (pw g p.2.2) = pw g (p.2.1 * p.2.2))
    (fun wr : (A.Ω × (Zq G × Zq G) × Zq G) × Zq G =>
      (A.comp wr.1.1 ((pw g wr.1.2.1.1, pw g wr.1.2.1.2), pw g wr.1.2.2)).run
          (tdO qd wr.2 (wr.1.2.1.2 + wr.2 * wr.1.2.1.1)) 0 ≠
        (A.comp wr.1.1 ((pw g wr.1.2.1.1, pw g wr.1.2.1.2), pw g wr.1.2.2)).run
          (stO (twinFam g) qd (wr.1.2.1.1, wr.1.2.1.2)) 0)
    qd
    (by
      rintro ⟨ω, ⟨x1, x2⟩, y⟩ r hE hB
      simp only [not_not] at hB
      exact twinRed_run_eq g qd A ω r x1 x2 y hB hE)
    (by
      rintro ⟨ω, ⟨x1, x2⟩, y⟩
      obtain ⟨s, hs, h⟩ := run_diff g hp qd x1 x2 (A.comp ω ((pw g x1, pw g x2), pw g y)) 0
      exact ⟨s, by simpa using hs, fun r hr => h r hr⟩)
  rw [ZMod.card] at key
  exact key

/-! ## Trapdoor test, full statement -/

def rsEquiv (G : Type) [CommGroup G] [Fintype G] (x1 : Zq G) :
    Zq G × Zq G ≃ Zq G × Zq G where
  toFun p := (p.2, p.1 + p.2 * x1)
  invFun p := (p.2 - p.1 * x1, p.1)
  left_inv := by rintro ⟨a, b⟩; simp
  right_inv := by rintro ⟨a, b⟩; simp

theorem trapdoor_test (g : G) (hp : (Fintype.card G).Prime) (hg : g ≠ 1) :
    (∀ (X1 : G) (r : Zq G), Function.Bijective (fun s : Zq G => tdX2 g X1 r s)) ∧
    (∀ (x1 r s : Zq G) (Y Z1 Z2 : G),
      twinP x1 (s - r * x1) Y Z1 Z2 = true → tdTest r s Y Z1 Z2 = true) ∧
    (∀ (x1 : Zq G) (F : G → G → G × G × G),
      prob (fun rs : Zq G × Zq G =>
        tdTest rs.1 rs.2
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.2 ≠
          twinP x1 (rs.2 - rs.1 * x1)
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.2) ≤
        1 / (Fintype.card G : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X1 r
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ZMod.card _⟩
    intro s s' h
    simp only [tdX2] at h
    have h1 : pw g s = pw g s' := mul_right_cancel h
    have h2 : pw g (s - s') = 1 := by rw [pw_sub, h1, mul_inv_cancel]
    exact sub_eq_zero.mp (pw_eq_one hp hg h2)
  · intro x1 r s Y Z1 Z2 h
    unfold twinP at h
    rw [decide_eq_true_iff] at h
    have h3 : tdTest r ((s - r * x1) + r * x1) Y Z1 Z2 = true := by
      rw [tdTest_iff, h.1, h.2]; simp [pw_one_base]
    rwa [sub_add_cancel] at h3
  · intro x1 F
    rw [← prob_equiv (rsEquiv G x1)]
    have key := prob_fiber_le (Ω := Zq G) (R := Zq G)
      (fun p : Zq G × Zq G =>
        tdTest p.2 (p.1 + p.2 * x1) (F (pw g x1) (pw g p.1)).1 (F (pw g x1) (pw g p.1)).2.1
            (F (pw g x1) (pw g p.1)).2.2 ≠
          twinP x1 p.1 (F (pw g x1) (pw g p.1)).1 (F (pw g x1) (pw g p.1)).2.1
            (F (pw g x1) (pw g p.1)).2.2) 1
      (fun x2 => bad_r hp x1 x2 (F (pw g x1) (pw g x2)).1 (F (pw g x1) (pw g x2)).2.1
        (F (pw g x1) (pw g x2)).2.2)
    rw [ZMod.card] at key
    refine le_trans (le_of_eq ?_) (by simpa using key)
    apply prob_congr
    rintro ⟨x2, r⟩
    simp only [rsEquiv, Equiv.coe_fn_mk, tdX2_eq, add_sub_cancel_right]

/-! ## Twin DH versus CDH -/

theorem prob_sq_le {A B : Type*} [Fintype A] [Fintype B] (W : A × B → Prop) :
    prob W ^ 2 ≤ prob (fun w : (A × A) × B => W (w.1.1, w.2) ∧ W (w.1.2, w.2)) := by
  classical
  rw [prob_eq_sum, prob_eq_sum, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  set f : B → ℝ := fun b => ∑ a : A, if W (a, b) then (1:ℝ) else 0 with hf
  have h1 : ∀ b : B, (∑ aa : A × A, if W (aa.1, b) ∧ W (aa.2, b) then (1:ℝ) else 0) = f b ^ 2 := by
    intro b
    rw [Fintype.sum_prod_type, sq, hf]
    simp only
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
    by_cases h1 : W (a1, b) <;> by_cases h2 : W (a2, b) <;> simp [h1, h2]
  simp only [h1]
  have cs : (∑ b : B, f b) ^ 2 ≤ (Fintype.card B : ℝ) * ∑ b : B, f b ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset B)) (f := f)
    simpa using this
  have hS2 : 0 ≤ ∑ b : B, f b ^ 2 := Finset.sum_nonneg (fun b _ => sq_nonneg _)
  simp only [Fintype.card_prod]
  push_cast
  rcases Nat.eq_zero_or_pos (Fintype.card A) with ha | ha
  · simp [ha]
  rcases Nat.eq_zero_or_pos (Fintype.card B) with hb | hb
  · simp [hb]
  have ha' : (0:ℝ) < Fintype.card A := by exact_mod_cast ha
  have hb' : (0:ℝ) < Fintype.card B := by exact_mod_cast hb
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ b : B, f b) ^ 2 * ((Fintype.card A : ℝ) * Fintype.card A * Fintype.card B)
      ≤ ((Fintype.card B : ℝ) * ∑ b : B, f b ^ 2) *
          ((Fintype.card A : ℝ) * Fintype.card A * Fintype.card B) := by gcongr
    _ = (∑ b : B, f b ^ 2) * ((Fintype.card A : ℝ) * Fintype.card B) ^ 2 := by ring

theorem stO_zero (F : Fam G) (sk : F.S) :
    stO F 0 sk = fun (v : ℕ) (_ : G × F.Z) => (false, v) := by
  funext v q; simp [stO]

theorem cdh_twin_equiv (g : G) :
    (∀ A : StAdv (twinFam g), advStrong g (twinFam g) 0 A ≤ advCDH g (cdhOfTwin g A)) ∧
    (∀ (qd : ℕ) (C : CDHAdv G),
      advCDH g C ^ 2 ≤ advStrong g (twinFam g) qd (twinOfCDH g C)) := by
  constructor
  · intro A
    let e : A.Ω × (Zq G × Zq G) × Zq G ≃ (A.Ω × Zq G) × Zq G × Zq G :=
      ⟨fun p => ((p.1, p.2.1.2), p.2.1.1, p.2.2), fun p => (p.1.1, (p.2.1, p.1.2), p.2.2),
        fun _ => rfl, fun _ => rfl⟩
    have h := prob_equiv e (fun p : (A.Ω × Zq G) × Zq G × Zq G =>
      (cdhOfTwin g A).run p.1 (pw g p.2.1) (pw g p.2.2) = pw g (p.2.1 * p.2.2))
    unfold advStrong
    refine le_trans ?_ (le_of_eq h)
    apply prob_mono
    rintro ⟨ω, ⟨x1, x2⟩, y⟩ hw
    simp only [stO_zero] at hw
    show ((A.comp ω ((pw g x1, pw g x2), pw g y)).run
      (fun (v : ℕ) (_ : G × (G × G)) => (false, v)) 0).1.1 = pw g (x1 * y)
    rw [hw]
    show pw (pw g y) x1 = pw g (x1 * y)
    rw [pw_mul, mul_comm]
  · intro qd C
    let W : (C.Ω × Zq G) × Zq G → Prop := fun p =>
      C.run p.1.1 (pw g p.1.2) (pw g p.2) = pw g (p.1.2 * p.2)
    let e1 : C.Ω × Zq G × Zq G ≃ (C.Ω × Zq G) × Zq G :=
      ⟨fun p => ((p.1, p.2.1), p.2.2), fun p => (p.1.1, p.1.2, p.2), fun _ => rfl, fun _ => rfl⟩
    let e2 : (C.Ω × C.Ω) × (Zq G × Zq G) × Zq G ≃ ((C.Ω × Zq G) × (C.Ω × Zq G)) × Zq G :=
      ⟨fun p => (((p.1.1, p.2.1.1), (p.1.2, p.2.1.2)), p.2.2),
        fun p => ((p.1.1.1, p.1.2.1), (p.1.1.2, p.1.2.2), p.2), fun _ => rfl, fun _ => rfl⟩
    have h1 : advCDH g C = prob W := prob_equiv e1 W
    have h2 := prob_equiv e2 (fun w : ((C.Ω × Zq G) × (C.Ω × Zq G)) × Zq G =>
      W (w.1.1, w.2) ∧ W (w.1.2, w.2))
    rw [h1]
    refine (prob_sq_le W).trans ?_
    refine le_trans (le_of_eq h2.symm) ?_
    unfold advStrong
    apply prob_mono
    rintro ⟨⟨ω1, ω2⟩, ⟨x1, x2⟩, y⟩ ⟨hw1, hw2⟩
    show (C.run ω1 (pw g x1) (pw g y), C.run ω2 (pw g x2) (pw g y)) =
      (pw (pw g y) x1, pw (pw g y) x2)
    have hw1' : C.run ω1 (pw g x1) (pw g y) = pw g (x1 * y) := hw1
    have hw2' : C.run ω2 (pw g x2) (pw g y) = pw g (x2 * y) := hw2
    rw [hw1', hw2', pw_mul, pw_mul, mul_comm y x1, mul_comm y x2]

end CityTwinDH.PSol

open CityTwinDH in
theorem solution {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] (g : G) (hp : (Fintype.card G).Prime) (hg : g ≠ 1) :
    (∀ (X1 : G) (r : Zq G), Function.Bijective (fun s : Zq G => tdX2 g X1 r s)) ∧
    (∀ (x1 r s : Zq G) (Y Z1 Z2 : G),
      twinP x1 (s - r * x1) Y Z1 Z2 = true → tdTest r s Y Z1 Z2 = true) ∧
    (∀ (x1 : Zq G) (F : G → G → G × G × G),
      prob (fun rs : Zq G × Zq G =>
        tdTest rs.1 rs.2
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.2 ≠
          twinP x1 (rs.2 - rs.1 * x1)
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.1
            (F (pw g x1) (tdX2 g (pw g x1) rs.1 rs.2)).2.2) ≤
        1 / (Fintype.card G : ℝ)) :=
  CityTwinDH.PSol.trapdoor_test g hp hg
