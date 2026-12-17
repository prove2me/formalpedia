-- Prove2me | solution 1 for Mendonca2026.defect_one
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:52:40.664577+00:00
-- url     : https://prove2.me/submissions/47a026ab-325b-4f45-ada3-a23786ee3988

import Mathlib
import Definitions.hex_81.hex_21.Def_Mendonca2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Mendonca2026

namespace Mendonca2026

lemma inf_coe_spec (m : Multiset ℕ) (hm : m ≠ 0) :
    ∃ x ∈ m, (m.map (fun c => ((c : ℕ) : WithTop ℕ))).inf = (x : WithTop ℕ) ∧ ∀ y ∈ m, x ≤ y := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hm
  | cons a m ih =>
    by_cases h0 : m = 0
    · subst h0; exact ⟨a, by simp, by simp, by simp⟩
    · obtain ⟨x, hx, hinf, hle⟩ := ih h0
      rcases le_total a x with hax | hxa
      · refine ⟨a, Multiset.mem_cons_self _ _, ?_, ?_⟩
        · simp only [Multiset.map_cons, Multiset.inf_cons, hinf]
          exact inf_eq_left.2 (by exact_mod_cast hax)
        · intro y hy; rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact le_rfl
          · exact hax.trans (hle y hy)
      · refine ⟨x, Multiset.mem_cons_of_mem hx, ?_, ?_⟩
        · simp only [Multiset.map_cons, Multiset.inf_cons, hinf]
          exact inf_eq_right.2 (by exact_mod_cast hxa)
        · intro y hy; rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact hxa
          · exact hle y hy

/-- The `min` value is the value of some child, and is at most every child value. -/
lemma min_spec (m : Multiset ℕ) (hm : m ≠ 0) :
    ∃ x ∈ m, ((m.map (fun c => ((c : ℕ) : WithTop ℕ))).inf).untopD 0 = x ∧ ∀ y ∈ m, x ≤ y := by
  obtain ⟨x, hx, hinf, hle⟩ := inf_coe_spec m hm
  exact ⟨x, hx, by rw [hinf]; rfl, hle⟩


lemma val_plus (q n : ℕ) (s : Sym (Cls q n) q) :
    val q (n + 1) (Op.plus, s) = (s.1.map (val q n)).sum := rfl

lemma val_min (q n : ℕ) (s : Sym (Cls q n) q) :
    val q (n + 1) (Op.min, s) =
      ((s.1.map (fun c => ((val q n c : ℕ) : WithTop ℕ))).inf).untopD 0 := rfl

lemma val_map_ne_zero (q n : ℕ) (hq : 1 ≤ q) (s : Sym (Cls q n) q) : s.1.map (val q n) ≠ 0 := by
  intro h
  have := congrArg Multiset.card h
  simp at this; omega

/-- The value of a `min` vertex is the value of one of its children, and is at most every child
value. -/
lemma val_min_spec (q n : ℕ) (hq : 1 ≤ q) (s : Sym (Cls q n) q) :
    ∃ c ∈ s.1, val q (n + 1) (Op.min, s) = val q n c ∧
      ∀ d ∈ s.1, val q n c ≤ val q n d := by
  obtain ⟨x, hx, hval, hle⟩ := min_spec _ (val_map_ne_zero q n hq s)
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  refine ⟨c, hc, ?_, fun d hd => hle _ (Multiset.mem_map_of_mem _ hd)⟩
  rw [val_min]; simpa [Multiset.map_map, Function.comp_def] using hval

theorem val_bounds (q N : ℕ) (hq : 1 ≤ q) (c : Cls q N) : 1 ≤ val q N c ∧ val q N c ≤ q ^ N := by
  induction N with
  | zero => exact ⟨le_rfl, by simp [val]⟩
  | succ n ih =>
    obtain ⟨op, s⟩ := c
    have hcard : (s.1.map (val q n)).card = q := by simp
    cases op with
    | plus =>
      rw [val_plus]
      refine ⟨?_, ?_⟩
      · have := Multiset.card_nsmul_le_sum (s := s.1.map (val q n)) (a := 1)
          (fun x hx => by obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx; exact (ih c).1)
        rw [hcard, smul_eq_mul, mul_one] at this; omega
      · have := Multiset.sum_le_card_nsmul (s.1.map (val q n)) (q ^ n)
          (fun x hx => by obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx; exact (ih c).2)
        rw [hcard, smul_eq_mul] at this; rw [pow_succ]; linarith
    | min =>
      obtain ⟨c, -, hc, -⟩ := val_min_spec q n hq s
      rw [hc]
      refine ⟨(ih c).1, (ih c).2.trans ?_⟩
      exact Nat.pow_le_pow_right hq (Nat.le_succ n)

lemma sum_modEq_card (k : ℕ) (m : Multiset ℕ) (h : ∀ x ∈ m, x ≡ 1 [MOD k]) :
    m.sum ≡ m.card [MOD k] := by
  induction m using Multiset.induction_on with
  | empty => simp; rfl
  | cons a m ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rw [add_comm (Multiset.card m) 1]
    exact (h a (Multiset.mem_cons_self _ _)).add (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

theorem val_modEq (q N : ℕ) (hq : 1 ≤ q) (c : Cls q N) : val q N c ≡ 1 [MOD q - 1] := by
  induction N with
  | zero => rfl
  | succ n ih =>
    obtain ⟨op, s⟩ := c
    cases op with
    | plus =>
      rw [val_plus]
      have h1 := sum_modEq_card (q - 1) (s.1.map (val q n))
        (fun x hx => by obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx; exact ih c)
      have hcard : (s.1.map (val q n)).card = q := by simp
      rw [hcard] at h1
      refine h1.trans ?_
      have : q = (q - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact Nat.add_modEq_left
    | min =>
      obtain ⟨c, -, hc, -⟩ := val_min_spec q n hq s
      rw [hc]; exact ih c

theorem root_plus (q N j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j) (hjN : j < q ^ N) (op : Op)
    (s : Sym (Cls q N) q) (h : val q (N + 1) (op, s) + (q - 1) * j = q ^ (N + 1)) :
    op = Op.plus := by
  cases op with
  | plus => rfl
  | min =>
    exfalso
    obtain ⟨c, -, hc, -⟩ := val_min_spec q N (by omega) s
    have hb := (val_bounds q N (by omega) c).2
    rw [hc] at h
    have h1 : (q - 1) * j < (q - 1) * q ^ N := Nat.mul_lt_mul_of_pos_left hjN (by omega)
    have h2 : q ^ (N + 1) = (q - 1) * q ^ N + q ^ N := by
      rw [pow_succ]; zify [show 1 ≤ q by omega]; ring
    have := hj
    omega

/-- The all-sum class. -/
def allPlus (q : ℕ) : (n : ℕ) → Cls q n
  | 0 => ()
  | n + 1 => (Op.plus, Sym.replicate q (allPlus q n))

lemma val_allPlus (q n : ℕ) : val q n (allPlus q n) = q ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show val q (n + 1) (Op.plus, Sym.replicate q (allPlus q n)) = _
    rw [val_plus]
    simp [Sym.replicate, ih, pow_succ, mul_comm]

lemma all_eq_of_sum (b : ℕ) (m : Multiset ℕ) (hle : ∀ x ∈ m, x ≤ b) (hs : m.sum = m.card * b) :
    ∀ x ∈ m, x = b := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.sum_cons, Multiset.card_cons] at hs
    have ha := hle a (Multiset.mem_cons_self _ _)
    have hm := Multiset.sum_le_card_nsmul m b (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
    rw [smul_eq_mul] at hm
    have hab : a = b := by nlinarith
    have hms : m.sum = m.card * b := by rw [hab] at hs; nlinarith
    intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact hab
    · exact ih (fun y hy => hle y (Multiset.mem_cons_of_mem hy)) hms x hx

lemma eq_allPlus (q n : ℕ) (hq : 2 ≤ q) (c : Cls q n) (h : val q n c = q ^ n) :
    c = allPlus q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨op, s⟩ := c
    cases op with
    | min =>
      exfalso
      obtain ⟨c, -, hc, -⟩ := val_min_spec q n (by omega) s
      have hb := (val_bounds q n (by omega) c).2
      rw [hc] at h
      have : q ^ n < q ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    | plus =>
      rw [val_plus] at h
      have hcard : (s.1.map (val q n)).card = q := by simp
      have hall := all_eq_of_sum (q ^ n) (s.1.map (val q n))
        (fun x hx => by
          obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx; exact (val_bounds q n (by omega) c).2)
        (by rw [h, hcard, pow_succ, mul_comm])
      show (Op.plus, s) = (Op.plus, Sym.replicate q (allPlus q n))
      congr 1
      rw [Sym.eq_replicate_iff]
      intro b hb
      exact ih b (hall _ (Multiset.mem_map_of_mem _ hb))

/-- The unique class of defect one at depth `n + 1`: one bottom-level minimum, all other vertices
sums. -/
def oneMin (q : ℕ) (hq : 1 ≤ q) : (n : ℕ) → Cls q (n + 1)
  | 0 => (Op.min, Sym.replicate q ())
  | n + 1 => (Op.plus, ⟨oneMin q hq n ::ₘ Multiset.replicate (q - 1) (allPlus q (n + 1)),
      by simp; omega⟩)

lemma val_oneMin (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    val q (n + 1) (oneMin q (by omega) n) + (q - 1) = q ^ (n + 1) := by
  induction n with
  | zero =>
    show val q 1 (Op.min, Sym.replicate q ()) + (q - 1) = q ^ 1
    obtain ⟨c, -, hc, -⟩ := val_min_spec q 0 (by omega) (Sym.replicate q ())
    rw [hc]; show 1 + (q - 1) = q ^ 1; rw [pow_one]; omega
  | succ n ih =>
    erw [val_plus]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate, Multiset.sum_replicate,
      val_allPlus, smul_eq_mul]
    have h2 : q ^ (n + 1 + 1) = (q - 1) * q ^ (n + 1) + q ^ (n + 1) := by
      rw [pow_succ]; zify [show 1 ≤ q by omega]; ring
    omega

lemma eq_oneMin (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (c : Cls q (n + 1))
    (h : val q (n + 1) c + (q - 1) = q ^ (n + 1)) : c = oneMin q (by omega) n := by
  induction n with
  | zero =>
    obtain ⟨op, s⟩ := c
    cases op with
    | plus =>
      exfalso
      rw [val_plus] at h
      have : (s.1.map (val q 0)).sum = q := by
        have : ∀ x ∈ s.1.map (val q 0), x = 1 := by
          intro x hx; obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hx; rfl
        rw [Multiset.eq_replicate_card.2 this]; simp
      rw [this, zero_add, pow_one] at h; omega
    | min =>
      show (Op.min, s) = (Op.min, Sym.replicate (α := Cls q 0) q ())
      congr 1; exact Sym.eq_replicate_iff.2 (fun b _ => rfl)
  | succ n ih =>
    obtain ⟨op, s⟩ := c
    have hop := root_plus q (n + 1) 1 hq le_rfl (Nat.one_lt_pow (by omega) (by omega)) op s
      (by simpa using h)
    subst hop
    rw [val_plus] at h
    have hb : ∀ d ∈ s.1, val q (n + 1) d ≤ q ^ (n + 1) := fun d _ => (val_bounds q _ (by omega) d).2
    have hcard : (s.1.map (val q (n + 1))).card = q := by simp
    -- some child is below the maximum
    have hex : ∃ x ∈ s.1, val q (n + 1) x < q ^ (n + 1) := by
      by_contra hne
      push Not at hne
      have hall : ∀ y ∈ s.1.map (val q (n + 1)), y = q ^ (n + 1) := by
        intro y hy; obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hy; exact le_antisymm (hb d hd) (hne d hd)
      rw [Multiset.eq_replicate_card.2 hall, Multiset.sum_replicate, hcard, smul_eq_mul] at h
      rw [pow_succ q (n + 1), mul_comm (q ^ (n + 1)) q] at h; omega
    obtain ⟨x, hx, hxlt⟩ := hex
    -- its deficit is a positive multiple of q - 1
    have hmod := val_modEq q (n + 1) (by omega) x
    have hmax : q ^ (n + 1) ≡ 1 [MOD q - 1] := by
      have := val_modEq q (n + 1) (by omega) (allPlus q (n + 1)); rwa [val_allPlus] at this
    have hdef : val q (n + 1) x + (q - 1) ≤ q ^ (n + 1) := by
      have h1 : (q - 1) ∣ q ^ (n + 1) - val q (n + 1) x :=
        (Nat.modEq_iff_dvd' hxlt.le).1 (hmod.trans hmax.symm)
      obtain ⟨k, hk⟩ := h1
      have hk0 : k ≠ 0 := by rintro rfl; omega
      have : q - 1 ≤ (q - 1) * k := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)
      omega
    -- the rest of the children
    set r := s.1.erase x with hr
    have hs : s.1 = x ::ₘ r := (Multiset.cons_erase hx).symm
    have hrcard : r.card = q - 1 := by
      have h1 := congrArg Multiset.card hs
      have h2 : Multiset.card s.1 = q := s.2
      rw [Multiset.card_cons] at h1; omega
    have hrle : ∀ d ∈ r, val q (n + 1) d ≤ q ^ (n + 1) :=
      fun d hd => hb d (Multiset.mem_of_mem_erase hd)
    have hrsum_le := Multiset.sum_le_card_nsmul (r.map (val q (n + 1))) (q ^ (n + 1))
      (fun y hy => by obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hy; exact hrle d hd)
    rw [smul_eq_mul, Multiset.card_map, hrcard] at hrsum_le
    rw [hs, Multiset.map_cons, Multiset.sum_cons] at h
    have hpow : q ^ (n + 2) = (q - 1) * q ^ (n + 1) + q ^ (n + 1) := by
      rw [pow_succ]; zify [show 1 ≤ q by omega]; ring
    have hxval : val q (n + 1) x + (q - 1) = q ^ (n + 1) := by nlinarith
    have hrsum : (r.map (val q (n + 1))).sum = (r.map (val q (n + 1))).card * q ^ (n + 1) := by
      rw [Multiset.card_map, hrcard]; nlinarith
    have hrall := all_eq_of_sum _ _ (fun y hy => by
      obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hy; exact hrle d hd) hrsum
    have hxeq : x = oneMin q (by omega) n := ih x hxval
    have hreq : r = Multiset.replicate (q - 1) (allPlus q (n + 1)) := by
      rw [Multiset.eq_replicate]
      exact ⟨hrcard, fun d hd => eq_allPlus q _ hq d (hrall _ (Multiset.mem_map_of_mem _ hd))⟩
    show (Op.plus, s) = (Op.plus, _)
    congr 1
    apply Subtype.ext
    show s.1 = oneMin q (by omega) n ::ₘ Multiset.replicate (q - 1) (allPlus q (n + 1))
    rw [hs, hxeq, hreq]

theorem defect_one_arch (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) : A q N 1 = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [A, Finset.card_eq_one]
  refine ⟨oneMin q (by omega) n, ?_⟩
  ext c
  simp only [mul_one, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨eq_oneMin q hq n c, fun h => h ▸ val_oneMin q hq n⟩

end Mendonca2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Mendonca2026 in
theorem solution (q N : ℕ) (hq : 2 ≤ q) (hN : 1 ≤ N) : A q N 1 = 1 := by
  apply Mendonca2026.defect_one_arch <;> assumption
