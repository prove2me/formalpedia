-- Prove2me | solution 1 for Erdos195.max_rule_cascade
-- status  : ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-23T05:42:54.961772+00:00
-- url     : https://prove2.me/submissions/8bcc1b0c-bd2e-46d7-97f5-ceaabe1a62a6

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Erdos195_tree

namespace E195Tree
open Erdos195

lemma two_pow_val_dvd (r : ℤ) : (2 : ℤ) ^ padicValInt 2 r ∣ r := by
  have := padicValInt_dvd (p := 2) r
  simpa using this

lemma odd_part (r : ℤ) (hr : r ≠ 0) : r / 2 ^ padicValInt 2 r % 2 = 1 := by
  by_contra h
  have h2 : (2 : ℤ) ∣ r / 2 ^ padicValInt 2 r := by omega
  obtain ⟨s, hs⟩ := h2
  have hr' : r = 2 ^ padicValInt 2 r * (r / 2 ^ padicValInt 2 r) :=
    (Int.mul_ediv_cancel' (two_pow_val_dvd r)).symm
  have hd : ((2 : ℕ) : ℤ) ^ (padicValInt 2 r + 1) ∣ r := ⟨s, by
    push_cast
    calc r = 2 ^ padicValInt 2 r * (r / 2 ^ padicValInt 2 r) := hr'
      _ = 2 ^ (padicValInt 2 r + 1) * s := by rw [hs]; ring⟩
  rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) _ r).1 hd with h0 | h0
  · exact hr h0
  · omega

lemma div_pow_add_mul (a r j : ℤ) :
    (a + j * r) / 2 ^ padicValInt 2 r = a / 2 ^ padicValInt 2 r + j * (r / 2 ^ padicValInt 2 r) := by
  have h : (2 : ℤ) ^ padicValInt 2 r ≠ 0 := pow_ne_zero _ (by norm_num)
  have e : a + j * r = a + (j * (r / 2 ^ padicValInt 2 r)) * 2 ^ padicValInt 2 r := by
    rw [mul_assoc, Int.ediv_mul_cancel (two_pow_val_dvd r)]
  rw [e, Int.add_mul_ediv_right _ _ h]

lemma dvd_of_le_val {d : ℤ} {n : ℕ} (h : n ≤ padicValInt 2 d) : (2 : ℤ) ^ n ∣ d :=
  (pow_dvd_pow 2 h).trans (two_pow_val_dvd d)

lemma le_val_of_dvd {d : ℤ} (hd : d ≠ 0) {n : ℕ} (h : (2 : ℤ) ^ n ∣ d) : n ≤ padicValInt 2 d := by
  have h' : ((2 : ℕ) : ℤ) ^ n ∣ d := by exact_mod_cast h
  rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) n d).1 h' with h0 | h0
  · exact absurd h0 hd
  · exact h0

lemma digit_eq_of_dvd {x y : ℤ} {j : ℕ} (h : (2 : ℤ) ^ (j + 1) ∣ y - x) :
    x / 2 ^ j % 2 = y / 2 ^ j % 2 := by
  obtain ⟨t, ht⟩ := h
  have hy : y = x + (2 * t) * 2 ^ j := by rw [pow_succ] at ht; linarith
  have h0 : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hy, Int.add_mul_ediv_right _ _ h0]
  omega

lemma digit_ne {x y : ℤ} (hne : x ≠ y) :
    (y / 2 ^ padicValInt 2 (y - x) % 2 = 1 ↔ ¬ x / 2 ^ padicValInt 2 (y - x) % 2 = 1) := by
  have hr : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hq := odd_part (y - x) hr
  have hy := div_pow_add_mul x (y - x) 1
  rw [show x + 1 * (y - x) = y by ring, one_mul] at hy
  rw [hy]
  omega

lemma padicValInt_sub_comm (x y : ℤ) : padicValInt 2 (x - y) = padicValInt 2 (y - x) := by
  rw [padicValInt, padicValInt, ← Int.natAbs_neg, neg_sub]

lemma emod_eq_of_dvd {x y : ℤ} {k : ℕ} (h : (2 : ℤ) ^ k ∣ y - x) : x % 2 ^ k = y % 2 ^ k :=
  (Int.modEq_iff_dvd.2 h)

/-- bit flip at the difference valuation, as `bitOne`. -/
lemma bit_ne {x y : ℤ} (hne : x ≠ y) :
    (bitOne y (padicValInt 2 (y - x)) ↔ ¬ bitOne x (padicValInt 2 (y - x))) := digit_ne hne

lemma treeLt_step (θ : ℕ → ℤ → Bool) {a r : ℤ} (hr : r ≠ 0) (j : ℤ) :
    treeLt θ (a + j * r) (a + (j + 1) * r) ↔
      ((a / 2 ^ padicValInt 2 r + j * (r / 2 ^ padicValInt 2 r)) % 2 = 1 ↔
        θ (padicValInt 2 r) (a % 2 ^ padicValInt 2 r) = true) := by
  have hdiff : a + (j + 1) * r - (a + j * r) = r := by ring
  have hm : (a + j * r) % 2 ^ padicValInt 2 r = a % 2 ^ padicValInt 2 r :=
    (emod_eq_of_dvd (by rw [show a + j * r - a = j * r by ring]; exact
      (two_pow_val_dvd r).mul_left j)).symm
  unfold treeLt bitOne
  rw [hdiff, div_pow_add_mul, hm]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by intro h'; apply hr; linarith, h⟩

lemma parity_alt {A q : ℤ} (hq : q % 2 = 1) (j : ℤ) :
    ((A + (j + 1) * q) % 2 = 1 ↔ ¬ (A + j * q) % 2 = 1) := by
  have : A + (j + 1) * q = (A + j * q) + q := by ring
  rw [this]; omega

theorem treeLt_no3AP (θ : ℕ → ℤ → Bool) : No3AP (treeLt θ) := by
  intro a r hr ⟨h1, h2⟩
  have e1 := (treeLt_step θ (a := a) hr 0).1 (by simpa using h1)
  have e2 := (treeLt_step θ (a := a) hr 1).1 (by
    have : a + 1 * r = a + r := by ring
    have h' : a + (1 + 1) * r = a + 2 * r := by ring
    rw [this, h']; exact h2)
  have hq1 := odd_part r hr
  have := parity_alt (A := a / 2 ^ padicValInt 2 r) hq1 0
  simp only [zero_add, one_mul, zero_mul, add_zero] at this e1 e2
  tauto

theorem treeLt_star (θ : ℕ → ℤ → Bool) : Star (treeLt θ) := by
  intro a r hr
  have h0 := treeLt_step θ (a := a) hr 0
  have h2 := treeLt_step θ (a := a) hr 2
  simp only [zero_mul, add_zero, zero_add, one_mul] at h0
  have e2 : a + (2 + 1) * r = a + 3 * r := by ring
  rw [e2] at h2
  rw [h0, h2]
  have : (a / 2 ^ padicValInt 2 r + 2 * (r / 2 ^ padicValInt 2 r)) % 2 =
      (a / 2 ^ padicValInt 2 r) % 2 := by omega
  rw [this]

theorem treeLt_trans (θ : ℕ → ℤ → Bool) {x y z : ℤ} (h1 : treeLt θ x y) (h2 : treeLt θ y z) :
    treeLt θ x z := by
  obtain ⟨hxy, c1⟩ := h1
  obtain ⟨hyz, c2⟩ := h2
  have d1 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have d2 : z - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyz)
  set k1 := padicValInt 2 (y - x) with hk1
  set k2 := padicValInt 2 (z - y) with hk2
  have nd1 : ¬ (2 : ℤ) ^ (k1 + 1) ∣ y - x := fun h => by
    have := le_val_of_dvd d1 h; omega
  have nd2 : ¬ (2 : ℤ) ^ (k2 + 1) ∣ z - y := fun h => by
    have := le_val_of_dvd d2 h; omega
  have e : z - x = (y - x) + (z - y) := by ring
  rcases lt_trichotomy k1 k2 with hlt | heq | hgt
  · have hd2 : (2 : ℤ) ^ (k1 + 1) ∣ z - y := dvd_of_le_val (by omega)
    have hd1 : (2 : ℤ) ^ k1 ∣ y - x := two_pow_val_dvd _
    have hd2' : (2 : ℤ) ^ k1 ∣ z - y := (pow_dvd_pow 2 (Nat.le_succ k1)).trans hd2
    have hxz : z - x ≠ 0 := by
      intro h0; apply nd1
      have : y - x = -(z - y) := by linarith
      rw [this]; exact (dvd_neg).2 hd2
    have hk3 : padicValInt 2 (z - x) = k1 := by
      apply le_antisymm
      · by_contra hc
        apply nd1
        have := dvd_of_le_val (d := z - x) (n := k1 + 1) (by omega)
        have : y - x = (z - x) - (z - y) := by ring
        rw [this]; exact dvd_sub ‹_› hd2
      · exact le_val_of_dvd hxz (by rw [e]; exact dvd_add hd1 hd2')
    refine ⟨fun h => hxz (by rw [h]; ring), ?_⟩
    rw [hk3]; exact c1
  · exfalso
    have dn := bit_ne hxy
    rw [← hk1] at dn
    rw [← heq] at c2
    have hm : x % 2 ^ k1 = y % 2 ^ k1 := emod_eq_of_dvd (two_pow_val_dvd _)
    rw [hm] at c1
    tauto
  · have hd1 : (2 : ℤ) ^ (k2 + 1) ∣ y - x := dvd_of_le_val (by omega)
    have hd2 : (2 : ℤ) ^ k2 ∣ z - y := two_pow_val_dvd _
    have hd1' : (2 : ℤ) ^ k2 ∣ y - x := (pow_dvd_pow 2 (Nat.le_succ k2)).trans hd1
    have hxz : z - x ≠ 0 := by
      intro h0; apply nd2
      have : z - y = -(y - x) := by linarith
      rw [this]; exact (dvd_neg).2 hd1
    have hk3 : padicValInt 2 (z - x) = k2 := by
      apply le_antisymm
      · by_contra hc
        apply nd2
        have := dvd_of_le_val (d := z - x) (n := k2 + 1) (by omega)
        have : z - y = (z - x) - (y - x) := by ring
        rw [this]; exact dvd_sub ‹_› hd1
      · exact le_val_of_dvd hxz (by rw [e]; exact dvd_add hd1' hd2)
    refine ⟨fun h => hxz (by rw [h]; ring), ?_⟩
    have hm : x % 2 ^ k2 = y % 2 ^ k2 := emod_eq_of_dvd hd1'
    unfold bitOne at c2 ⊢
    rw [hk3, hm, digit_eq_of_dvd hd1]; exact c2

theorem treeLt_total (θ : ℕ → ℤ → Bool) {x y : ℤ} (hne : x ≠ y) :
    treeLt θ x y ∨ treeLt θ y x := by
  by_cases h : (bitOne x (padicValInt 2 (y - x)) ↔
      θ (padicValInt 2 (y - x)) (x % 2 ^ padicValInt 2 (y - x)) = true)
  · exact Or.inl ⟨hne, h⟩
  · right
    refine ⟨Ne.symm hne, ?_⟩
    rw [padicValInt_sub_comm]
    have dn := bit_ne hne
    have hm : x % 2 ^ padicValInt 2 (y - x) = y % 2 ^ padicValInt 2 (y - x) :=
      emod_eq_of_dvd (two_pow_val_dvd _)
    rw [← hm]
    tauto

end E195Tree

namespace Erdos195
open E195Tree

theorem treeLt_isStrictTotalOrder (θ : ℕ → ℤ → Bool) : IsStrictTotalOrder ℤ (treeLt θ) where
  trichotomous a b h1 h2 := by
    by_contra hne
    rcases treeLt_total θ hne with h | h
    · exact h1 h
    · exact h2 h
  irrefl a h := h.1 rfl
  trans a b c h1 h2 := treeLt_trans θ h1 h2

/-- **Tree orders (Astra tree Thm 1).** -/
theorem treeLt_order_props (θ : ℕ → ℤ → Bool) :
    IsStrictTotalOrder ℤ (treeLt θ) ∧ No3AP (treeLt θ) ∧ Star (treeLt θ) :=
  ⟨treeLt_isStrictTotalOrder θ, treeLt_no3AP θ, treeLt_star θ⟩

/-- Ordinary ε-orders are the tree orders with node-independent witness. -/
theorem treeLt_const_eq_epsLt (ε : ℕ → Bool) : treeLt (fun k _ => ε k) = epsLt ε := rfl

end Erdos195

namespace E195Tree
open Erdos195

def SafeConds (R : ℤ → ℤ → Prop) (P : List ℤ) : Prop :=
  (∀ a r : ℤ, r ≠ 0 → a ∈ P → a + r ∈ P → a + 2 * r ∈ P →
      P.idxOf a < P.idxOf (a + r) → P.idxOf (a + r) < P.idxOf (a + 2 * r) →
      a + 3 * r ∈ P ∧ ¬ P.idxOf (a + 2 * r) < P.idxOf (a + 3 * r)) ∧
  (∀ a r : ℤ, r ≠ 0 → a ∈ P → a + r ∈ P → P.idxOf a < P.idxOf (a + r) → R a (a + r) →
      a + 2 * r ∈ P ∨ a + 3 * r ∈ P)

theorem safe_iff_conds {R : ℤ → ℤ → Prop} (hA : No3AP R) (hB : Star R) (P : List ℤ) :
    Safe R P ↔ SafeConds R P := by
  constructor
  · intro hS
    refine ⟨fun a r hr h0 h1 h2 i01 i12 => ?_, fun a r hr h0 h1 i01 hR => ?_⟩
    · by_cases h3 : a + 3 * r ∈ P
      · refine ⟨h3, fun i23 => hS a r hr ⟨Or.inl ⟨h0, h1, i01⟩, Or.inl ⟨h1, h2, i12⟩,
          Or.inl ⟨h2, h3, i23⟩⟩⟩
      · exact absurd ⟨Or.inl ⟨h0, h1, i01⟩, Or.inl ⟨h1, h2, i12⟩, Or.inr (Or.inl ⟨h2, h3⟩)⟩
          (hS a r hr)
    · by_contra hc
      push Not at hc
      exact hS a r hr ⟨Or.inl ⟨h0, h1, i01⟩, Or.inr (Or.inl ⟨h1, hc.1⟩),
        Or.inr (Or.inr ⟨hc.1, hc.2, (hB a r hr).1 hR⟩)⟩
  · rintro ⟨hi, hii⟩ a r hr ⟨c1, c2, c3⟩
    have e2 : a + r + r = a + 2 * r := by ring
    have e3 : a + r + 2 * r = a + 3 * r := by ring
    have hA' : ¬ (R (a + r) (a + 2 * r) ∧ R (a + 2 * r) (a + 3 * r)) := by
      have := hA (a + r) r hr; rw [e2, e3] at this; exact this
    rcases c1 with ⟨h0, h1, i01⟩ | ⟨h0, h1⟩ | ⟨h0, h1, R01⟩
    · rcases c2 with ⟨-, h2, i12⟩ | ⟨-, h2⟩ | ⟨h1', -⟩
      · obtain ⟨h3, n23⟩ := hi a r hr h0 h1 h2 i01 i12
        rcases c3 with ⟨-, -, i23⟩ | ⟨-, h3'⟩ | ⟨h2', -⟩
        · exact n23 i23
        · exact h3' h3
        · exact h2' h2
      · rcases c3 with ⟨h2', -⟩ | ⟨h2', -⟩ | ⟨-, h3, R23⟩
        · exact h2 h2'
        · exact h2 h2'
        · rcases hii a r hr h0 h1 i01 ((hB a r hr).2 R23) with h | h
          · exact h2 h
          · exact h3 h
      · exact h1' h1
    · rcases c2 with ⟨h1', -⟩ | ⟨h1', -⟩ | ⟨-, h2, R12⟩
      · exact h1 h1'
      · exact h1 h1'
      · rcases c3 with ⟨h2', -⟩ | ⟨h2', -⟩ | ⟨-, -, R23⟩
        · exact h2 h2'
        · exact h2 h2'
        · exact hA' ⟨R12, R23⟩
    · rcases c2 with ⟨h1', -⟩ | ⟨h1', -⟩ | ⟨-, -, R12⟩
      · exact h1 h1'
      · exact h1 h1'
      · exact hA a r hr ⟨R01, R12⟩

/-- In-order 3-AP condition. -/
def APC (Q : List ℤ) : Prop :=
  ∀ a b : ℤ, a ∈ Q → b ∈ Q → 2 * b - a ∈ Q → Q.idxOf a < Q.idxOf b →
    Q.idxOf b < Q.idxOf (2 * b - a) →
    3 * b - 2 * a ∈ Q ∧ Q.idxOf (3 * b - 2 * a) < Q.idxOf (2 * b - a)

lemma idx_ne {Q : List ℤ} {x y : ℤ} (hx : x ∈ Q) (hne : x ≠ y) : Q.idxOf x ≠ Q.idxOf y := by
  intro h
  exact hne ((List.idxOf_inj hx).1 h)

lemma conds_iff (R : ℤ → ℤ → Prop) (Q : List ℤ) :
    SafeConds R Q ↔ APC Q ∧ (∀ a b : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
      2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q → ¬ R a b) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b ha hb hc i1 i2 => ?_, fun a b ha hb i1 n2 n3 hR => ?_⟩
    · have hr : b - a ≠ 0 := by
        intro h; have : b = a := by linarith
        subst this; exact lt_irrefl _ i1
      have e1 : a + (b - a) = b := by ring
      have e2 : a + 2 * (b - a) = 2 * b - a := by ring
      have e3 : a + 3 * (b - a) = 3 * b - 2 * a := by ring
      have := h1 a (b - a) hr ha (by rw [e1]; exact hb) (by rw [e2]; exact hc)
        (by rw [e1]; exact i1) (by rw [e1, e2]; exact i2)
      rw [e2, e3] at this
      refine ⟨this.1, ?_⟩
      have hne : 3 * b - 2 * a ≠ 2 * b - a := by intro h; apply hr; linarith
      have := idx_ne this.1 hne
      omega
    · have hr : b - a ≠ 0 := by
        intro h; have : b = a := by linarith
        subst this; exact lt_irrefl _ i1
      have e1 : a + (b - a) = b := by ring
      have e2 : a + 2 * (b - a) = 2 * b - a := by ring
      have e3 : a + 3 * (b - a) = 3 * b - 2 * a := by ring
      have := h2 a (b - a) hr ha (by rw [e1]; exact hb) (by rw [e1]; exact i1)
        (by rw [e1]; exact hR)
      rw [e2, e3] at this
      tauto
  · rintro ⟨h1, h2⟩
    refine ⟨fun a r hr h0 h1' h2' i01 i12 => ?_, fun a r hr h0 h1' i01 hR => ?_⟩
    · have e2 : 2 * (a + r) - a = a + 2 * r := by ring
      have e3 : 3 * (a + r) - 2 * a = a + 3 * r := by ring
      have := h1 a (a + r) h0 h1' (by rw [e2]; exact h2') i01 (by rw [e2]; exact i12)
      rw [e2, e3] at this
      exact ⟨this.1, by omega⟩
    · have e2 : 2 * (a + r) - a = a + 2 * r := by ring
      have e3 : 3 * (a + r) - 2 * a = a + 3 * r := by ring
      by_contra hc
      push Not at hc
      exact h2 a (a + r) h0 h1' i01 (by rw [e2]; exact hc.1) (by rw [e3]; exact hc.2) hR

lemma not_treeLt_iff (θ : ℕ → ℤ → Bool) {a b : ℤ} (hne : a ≠ b) :
    ¬ treeLt θ a b ↔ (θ (padicValInt 2 (b - a)) (a % 2 ^ padicValInt 2 (b - a)) = true ↔
      bitOne b (padicValInt 2 (b - a))) := by
  have dn := bit_ne hne
  unfold treeLt
  constructor
  · intro h
    have : ¬ (bitOne a (padicValInt 2 (b - a)) ↔
        θ (padicValInt 2 (b - a)) (a % 2 ^ padicValInt 2 (b - a)) = true) :=
      fun h' => h ⟨hne, h'⟩
    tauto
  · rintro h ⟨-, h'⟩
    tauto

lemma ne_of_idx {Q : List ℤ} {a b : ℤ} (h : Q.idxOf a < Q.idxOf b) : a ≠ b := by
  rintro rfl; exact lt_irrefl _ h

end E195Tree

namespace Erdos195
open E195Tree

/-- **Tree characterization (Astra tree Thm 2).** -/
theorem treeLt_safe_iff (θ : ℕ → ℤ → Bool) (Q : List ℤ) :
    Safe (treeLt θ) Q ↔
      (∀ a b : ℤ, a ∈ Q → b ∈ Q → 2 * b - a ∈ Q → Q.idxOf a < Q.idxOf b →
          Q.idxOf b < Q.idxOf (2 * b - a) →
          3 * b - 2 * a ∈ Q ∧ Q.idxOf (3 * b - 2 * a) < Q.idxOf (2 * b - a)) ∧
      (∀ a b : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
          2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q →
          (θ (padicValInt 2 (b - a)) (a % 2 ^ padicValInt 2 (b - a)) = true ↔
            bitOne b (padicValInt 2 (b - a)))) := by
  rw [safe_iff_conds (treeLt_no3AP θ) (treeLt_star θ), conds_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b ha hb i n2 n3 => (not_treeLt_iff θ (ne_of_idx i)).1 (h2 a b ha hb i n2 n3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a b ha hb i n2 n3 => (not_treeLt_iff θ (ne_of_idx i)).2 (h2 a b ha hb i n2 n3)⟩

/-- **Safe for some tree witness iff no same-node conflict (Astra tree Thm 2, second part).** -/
theorem exists_treeLt_safe_iff (Q : List ℤ) :
    (∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) Q) ↔
      (∀ a b : ℤ, a ∈ Q → b ∈ Q → 2 * b - a ∈ Q → Q.idxOf a < Q.idxOf b →
          Q.idxOf b < Q.idxOf (2 * b - a) →
          3 * b - 2 * a ∈ Q ∧ Q.idxOf (3 * b - 2 * a) < Q.idxOf (2 * b - a)) ∧
      (∀ a b a' b' : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
          2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q →
          a' ∈ Q → b' ∈ Q → Q.idxOf a' < Q.idxOf b' →
          2 * b' - a' ∉ Q → 3 * b' - 2 * a' ∉ Q →
          padicValInt 2 (b - a) = padicValInt 2 (b' - a') →
          a % 2 ^ padicValInt 2 (b - a) = a' % 2 ^ padicValInt 2 (b - a) →
          (bitOne b (padicValInt 2 (b - a)) ↔ bitOne b' (padicValInt 2 (b - a)))) := by
  constructor
  · rintro ⟨θ, hS⟩
    obtain ⟨h1, h2⟩ := (treeLt_safe_iff θ Q).1 hS
    refine ⟨h1, fun a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk hr => ?_⟩
    have c := h2 a b ha hb i n2 n3
    have c' := h2 a' b' ha' hb' i' n2' n3'
    rw [← hk] at c'
    rw [← hr] at c'
    exact c.symm.trans c'
  · rintro ⟨h1, h2⟩
    classical
    let θ : ℕ → ℤ → Bool := fun k r => decide (∃ a b : ℤ, a ∈ Q ∧ b ∈ Q ∧
      Q.idxOf a < Q.idxOf b ∧ 2 * b - a ∉ Q ∧ 3 * b - 2 * a ∉ Q ∧
      padicValInt 2 (b - a) = k ∧ a % 2 ^ k = r ∧ bitOne b k)
    refine ⟨θ, (treeLt_safe_iff θ Q).2 ⟨h1, fun a b ha hb i n2 n3 => ?_⟩⟩
    simp only [θ, decide_eq_true_eq]
    constructor
    · rintro ⟨a', b', ha', hb', i', n2', n3', hk, hr, hbit⟩
      have := h2 a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk.symm hr.symm
      exact this.2 hbit
    · intro hbit
      exact ⟨a, b, ha, hb, i, n2, n3, rfl, rfl, hbit⟩

end Erdos195

namespace E195Tree
open Erdos195

lemma par_dvd (x d : ℤ) (k : ℕ) (hd : (2 : ℤ) ^ k ∣ d) :
    ((x + d) / 2 ^ k % 2 = x / 2 ^ k % 2 ↔ (2 : ℤ) ^ (k + 1) ∣ d) := by
  obtain ⟨m, rfl⟩ := hd
  have h0 : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [show x + 2 ^ k * m = x + m * 2 ^ k by ring, Int.add_mul_ediv_right _ _ h0, pow_succ,
    mul_dvd_mul_iff_left h0]
  omega

/-- Same-level pairs with congruent first entries mod `2^k` force the same bit iff the first
entries are congruent mod `2^(k+1)`. -/
lemma conflict_iff {a b a' b' : ℤ} (hab : a ≠ b) (hab' : a' ≠ b')
    (hk : padicValInt 2 (b - a) = padicValInt 2 (b' - a'))
    (hd : (2 : ℤ) ^ padicValInt 2 (b - a) ∣ a' - a) :
    ((bitOne b (padicValInt 2 (b - a)) ↔ bitOne b' (padicValInt 2 (b - a))) ↔
      (2 : ℤ) ^ (padicValInt 2 (b - a) + 1) ∣ a' - a) := by
  have d1 := bit_ne hab
  have d2 := bit_ne hab'
  rw [← hk] at d2
  have p := par_dvd a (a' - a) _ hd
  rw [show a + (a' - a) = a' by ring] at p
  unfold bitOne at d1 d2 ⊢
  rw [← p]
  constructor
  · intro h; omega
  · intro h; omega

lemma exists_safe_of (Q : List ℤ) (h1 : APC Q)
    (h2 : ∀ a b a' b' : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
          2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q →
          a' ∈ Q → b' ∈ Q → Q.idxOf a' < Q.idxOf b' →
          2 * b' - a' ∉ Q → 3 * b' - 2 * a' ∉ Q →
          padicValInt 2 (b - a) = padicValInt 2 (b' - a') →
          (2 : ℤ) ^ padicValInt 2 (b - a) ∣ a' - a →
          (2 : ℤ) ^ (padicValInt 2 (b - a) + 1) ∣ a' - a) :
    ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) Q := by
  refine (exists_treeLt_safe_iff Q).2 ⟨h1, fun a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk hr => ?_⟩
  have hd : (2 : ℤ) ^ padicValInt 2 (b - a) ∣ a' - a := Int.ModEq.dvd hr
  exact (conflict_iff (ne_of_idx i) (ne_of_idx i') hk hd).2
    (h2 a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk hd)

lemma idxOf_map_inj (f : ℤ → ℤ) (hf : Function.Injective f) (x : ℤ) :
    ∀ P : List ℤ, (P.map f).idxOf (f x) = P.idxOf x := by
  intro P
  induction P with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = x
    · subst h; simp
    · have : f a ≠ f x := fun h' => h (hf h')
      simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ this, ih]

lemma val_mul_odd {u d : ℤ} (hu : Odd u) (hd : d ≠ 0) :
    padicValInt 2 (u * d) = padicValInt 2 d := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [padicValInt.mul hu0 hd]
  have : padicValInt 2 u = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    rintro ⟨c, hc⟩; obtain ⟨e, he⟩ := hu; omega
  omega

lemma dvd_of_dvd_odd_mul {u d : ℤ} (hu : Odd u) {n : ℕ} (h : (2 : ℤ) ^ n ∣ u * d) :
    (2 : ℤ) ^ n ∣ d := by
  have hc : IsCoprime ((2 : ℤ) ^ n) u := (Int.isCoprime_two_left.mpr hu).pow_left
  exact hc.dvd_of_dvd_mul_left h

end E195Tree

namespace Erdos195
open E195Tree

/-- **Affine invariance (Astra tree Thm 3).** -/
theorem treeLt_safe_affine (u v : ℤ) (hu : Odd u) (θ : ℕ → ℤ → Bool) (Q : List ℤ)
    (h : Safe (treeLt θ) Q) :
    ∃ θ' : ℕ → ℤ → Bool, Safe (treeLt θ') (Q.map (fun x => u * x + v)) := by
  set g : ℤ → ℤ := fun x => u * x + v with hg
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have ginj : Function.Injective g := by
    intro x y hxy
    simp only [hg] at hxy
    exact mul_left_cancel₀ hu0 (by linarith)
  have mem : ∀ x, g x ∈ Q.map g ↔ x ∈ Q := fun x => List.mem_map_of_injective ginj
  have idx : ∀ x, (Q.map g).idxOf (g x) = Q.idxOf x := fun x => idxOf_map_inj g ginj x Q
  have pre : ∀ y ∈ Q.map g, ∃ x ∈ Q, g x = y := fun y hy => List.mem_map.1 hy
  have e2 : ∀ a b, 2 * g b - g a = g (2 * b - a) := fun a b => by simp only [hg]; ring
  have e3 : ∀ a b, 3 * g b - 2 * g a = g (3 * b - 2 * a) := fun a b => by simp only [hg]; ring
  have esub : ∀ a b, g b - g a = u * (b - a) := fun a b => by simp only [hg]; ring
  obtain ⟨h1, h2⟩ := (exists_treeLt_safe_iff Q).1 ⟨θ, h⟩
  apply exists_safe_of
  · intro A B hA hB hC i1 i2
    obtain ⟨a, ha, rfl⟩ := pre A hA
    obtain ⟨b, hb, rfl⟩ := pre B hB
    rw [e2, mem] at hC
    rw [e2, idx, idx] at i2
    rw [idx, idx] at i1
    obtain ⟨m, im⟩ := h1 a b ha hb hC i1 i2
    rw [e3, e2, mem, idx, idx]
    exact ⟨m, im⟩
  · intro A B A' B' hA hB i n2 n3 hA' hB' i' n2' n3' hk hd
    obtain ⟨a, ha, rfl⟩ := pre A hA
    obtain ⟨b, hb, rfl⟩ := pre B hB
    obtain ⟨a', ha', rfl⟩ := pre A' hA'
    obtain ⟨b', hb', rfl⟩ := pre B' hB'
    rw [idx, idx] at i i'
    rw [e2, mem] at n2 n2'
    rw [e3, mem] at n3 n3'
    have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_idx i).symm
    have hne' : b' - a' ≠ 0 := sub_ne_zero.mpr (ne_of_idx i').symm
    rw [esub, esub, val_mul_odd hu hne, val_mul_odd hu hne'] at hk
    rw [esub, esub, val_mul_odd hu hne] at hd ⊢
    have hd' := dvd_of_dvd_odd_mul hu hd
    have c := h2 a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk (emod_eq_of_dvd hd')
    have := (conflict_iff (ne_of_idx i) (ne_of_idx i') hk hd').1 c
    exact this.mul_left u

end Erdos195

namespace E195Tree
open Erdos195

lemma idx3 {p q u : ℤ} (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u) :
    [p, q, u].idxOf p = 0 ∧ [p, q, u].idxOf q = 1 ∧ [p, q, u].idxOf u = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [List.idxOf_cons, hpq, hpu, hqu, hpq.symm, hpu.symm, hqu.symm]

lemma idx4 {p q u v : ℤ} (hpq : p ≠ q) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v)
    (huv : u ≠ v) :
    [p, q, u, v].idxOf p = 0 ∧ [p, q, u, v].idxOf q = 1 ∧ [p, q, u, v].idxOf u = 2 ∧
      [p, q, u, v].idxOf v = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [List.idxOf_cons, hpq, hpu, hpv, hqu, hqv, huv, hpq.symm, hpu.symm, hpv.symm, hqu.symm,
      hqv.symm, huv.symm]

lemma pairs3 {p q u x y : ℤ} (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u) (hx : x ∈ [p, q, u])
    (hy : y ∈ [p, q, u]) (h : [p, q, u].idxOf x < [p, q, u].idxOf y) :
    (x = p ∧ y = q) ∨ (x = p ∧ y = u) ∨ (x = q ∧ y = u) := by
  obtain ⟨i0, i1, i2⟩ := idx3 hpq hpu hqu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    (simp only [i0, i1, i2] at h; first | omega | simp)

lemma triples3 {p q u x y z : ℤ} (hpq : p ≠ q) (hpu : p ≠ u) (hqu : q ≠ u) (hx : x ∈ [p, q, u])
    (hy : y ∈ [p, q, u]) (hz : z ∈ [p, q, u]) (h1 : [p, q, u].idxOf x < [p, q, u].idxOf y)
    (h2 : [p, q, u].idxOf y < [p, q, u].idxOf z) : x = p ∧ y = q ∧ z = u := by
  obtain ⟨i0, i1, i2⟩ := idx3 hpq hpu hqu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    (simp only [i0, i1, i2] at h1 h2; first | omega | simp)

lemma pairs4 {p q u v x y : ℤ} (hpq : p ≠ q) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u)
    (hqv : q ≠ v) (huv : u ≠ v) (hx : x ∈ [p, q, u, v]) (hy : y ∈ [p, q, u, v])
    (h : [p, q, u, v].idxOf x < [p, q, u, v].idxOf y) :
    (x = p ∧ y = q) ∨ (x = p ∧ y = u) ∨ (x = p ∧ y = v) ∨ (x = q ∧ y = u) ∨ (x = q ∧ y = v) ∨
      (x = u ∧ y = v) := by
  obtain ⟨i0, i1, i2, i3⟩ := idx4 hpq hpu hpv hqu hqv huv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    (simp only [i0, i1, i2, i3] at h; first | omega | simp)

lemma triples4 {p q u v x y z : ℤ} (hpq : p ≠ q) (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u)
    (hqv : q ≠ v) (huv : u ≠ v) (hx : x ∈ [p, q, u, v]) (hy : y ∈ [p, q, u, v])
    (hz : z ∈ [p, q, u, v]) (h1 : [p, q, u, v].idxOf x < [p, q, u, v].idxOf y)
    (h2 : [p, q, u, v].idxOf y < [p, q, u, v].idxOf z) :
    (x = p ∧ y = q ∧ z = u) ∨ (x = p ∧ y = q ∧ z = v) ∨ (x = p ∧ y = u ∧ z = v) ∨
      (x = q ∧ y = u ∧ z = v) := by
  obtain ⟨i0, i1, i2, i3⟩ := idx4 hpq hpu hpv hqu hqv huv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl <;>
    (simp only [i0, i1, i2, i3] at h1 h2; first | omega | simp)

lemma val_two_mul {x : ℤ} (hx : x ≠ 0) : padicValInt 2 (2 * x) = padicValInt 2 x + 1 := by
  rw [padicValInt.mul (by norm_num) hx]
  have : padicValInt 2 (2 : ℤ) = 1 := by
    rw [padicValInt]; simp
  omega

/-- Cross lemma: first entries `a,b`, a level different from `ν₂(b-a)`. -/
lemma cross {a b d : ℤ} {m : ℕ} (hab : a ≠ b) (hm : m ≠ padicValInt 2 (b - a))
    (hd : d = b - a ∨ d = a - b) (h : (2 : ℤ) ^ m ∣ d) : (2 : ℤ) ^ (m + 1) ∣ d := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have h' : (2 : ℤ) ^ m ∣ b - a := by
    rcases hd with rfl | rfl
    · exact h
    · rw [show b - a = -(a - b) by ring]; exact (dvd_neg).2 h
  have hle := le_val_of_dvd hne h'
  have h2 : (2 : ℤ) ^ (m + 1) ∣ b - a := dvd_of_le_val (by omega)
  rcases hd with rfl | rfl
  · exact h2
  · rw [show a - b = -(b - a) by ring]; exact (dvd_neg).2 h2

end E195Tree

namespace Erdos195
open E195Tree

/-- **Two-letter Tree Extension Lemma (Astra tree2 Thm 1).** -/
theorem two_letter_tree_extension (a b t : ℤ) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ)
      (if padicValInt 2 (b - a) = padicValInt 2 (t - b) then [a, b, 2 * t - b, t]
        else [a, b, t]) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have htb : t - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbt)
  split_ifs with hkl
  · set s := 2 * t - b with hs
    have hsb : s - b = 2 * (t - b) := by rw [hs]; ring
    have vsb : padicValInt 2 (s - b) = padicValInt 2 (b - a) + 1 := by
      rw [hsb, val_two_mul htb, hkl]
    have has : a ≠ s := by
      intro h
      have e : b - a = 2 * (b - t) := by rw [h, hs]; ring
      have hbt' : b - t ≠ 0 := sub_ne_zero.mpr hbt
      have := congrArg (padicValInt 2) e
      rw [val_two_mul hbt', padicValInt_sub_comm b t, ← hkl] at this
      omega
    have hbs : b ≠ s := by intro h; apply hbt; rw [hs] at h; linarith
    have hst : s ≠ t := by intro h; apply hbt; rw [hs] at h; linarith
    apply exists_safe_of
    · intro x y hx hy hz i1 i2
      rcases triples4 hab has hat hbs hbt hst hx hy hz i1 i2 with
        ⟨ex, ey, h⟩ | ⟨ex, ey, h⟩ | ⟨ex, ey, h⟩ | ⟨ex, ey, h⟩ <;> subst x y
      · exfalso
        have : b - a = 2 * (t - b) := by rw [hs] at h; linarith
        rw [this, val_two_mul htb] at hkl; omega
      · have e : 3 * b - 2 * a = s := by rw [hs, ← h]; ring
        rw [e]; obtain ⟨-, -, i2', i3'⟩ := idx4 hab has hat hbs hbt hst
        rw [h] at i2 ⊢
        refine ⟨by simp, ?_⟩; rw [i2', i3']; omega
      · have e : 3 * s - 2 * a = b := by rw [hs] at h ⊢; linarith
        rw [e]; obtain ⟨-, i1', -, i3'⟩ := idx4 hab has hat hbs hbt hst
        rw [h]
        refine ⟨by simp, ?_⟩; rw [i1', i3']; omega
      · exfalso; apply hbt; rw [hs] at h; linarith
    · -- open pairs start at `x` or are `(b, s)`
      have opn : ∀ x y, x ∈ [a, b, s, t] → y ∈ [a, b, s, t] →
          [a, b, s, t].idxOf x < [a, b, s, t].idxOf y → 2 * y - x ∉ [a, b, s, t] →
          x = a ∨ (x = b ∧ y = s) := by
        intro x y hx hy i n2
        rcases pairs4 hab has hat hbs hbt hst hx hy i with
          ⟨ex, -⟩ | ⟨ex, -⟩ | ⟨ex, -⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩ | ⟨ex, ey⟩
        · exact Or.inl ex
        · exact Or.inl ex
        · exact Or.inl ex
        · exact Or.inr ⟨ex, ey⟩
        · exfalso; apply n2; rw [ex, ey]; simp [hs]
        · exfalso; apply n2; rw [ex, ey, show 2 * t - s = b by rw [hs]; ring]; simp
      intro x y x' y' hx hy i n2 _ hx' hy' i' n2' _ hk hd
      rcases opn x y hx hy i n2 with ex | ⟨ex, ey⟩ <;>
        rcases opn x' y' hx' hy' i' n2' with ex' | ⟨ex', ey'⟩ <;>
        subst x x' <;> (try subst y) <;> (try subst y')
      · simp
      · exact cross hab (by rw [hk, vsb]; omega) (Or.inl rfl) hd
      · exact cross hab (by rw [vsb]; omega) (Or.inr rfl) hd
      · simp
  · apply exists_safe_of
    · intro x y hx hy hz i1 i2
      obtain ⟨ex, ey, h⟩ := triples3 hab hat hbt hx hy hz i1 i2
      subst x y
      exfalso; apply hkl
      rw [← h]; congr 1; ring
    · have opn : ∀ x y, x ∈ [a, b, t] → y ∈ [a, b, t] →
          [a, b, t].idxOf x < [a, b, t].idxOf y → x = a ∨ (x = b ∧ y = t) := by
        intro x y hx hy i
        rcases pairs3 hab hat hbt hx hy i with ⟨ex, -⟩ | ⟨ex, -⟩ | ⟨ex, ey⟩
        · exact Or.inl ex
        · exact Or.inl ex
        · exact Or.inr ⟨ex, ey⟩
      intro x y x' y' hx hy i _ _ hx' hy' i' _ _ hk hd
      rcases opn x y hx hy i with ex | ⟨ex, ey⟩ <;>
        rcases opn x' y' hx' hy' i' with ex' | ⟨ex', ey'⟩ <;>
        subst x x' <;> (try subst y) <;> (try subst y')
      · simp
      · exact cross hab (by rw [hk]; exact fun h => hkl h.symm) (Or.inl rfl) hd
      · exact cross hab (fun h => hkl h.symm) (Or.inr rfl) hd
      · simp

end Erdos195

namespace E195Tree
open Erdos195

lemma prefix_mono {P : ℕ → List ℤ} (hpre : ∀ n, P n <+: P (n + 1)) {m n : ℕ} (h : m ≤ n) :
    P m <+: P n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (hpre n)

lemma len_unbounded {P : ℕ → List ℤ} (hpre : ∀ n, P n <+: P (n + 1))
    (hcov : ∀ x, ∃ n, x ∈ P n) (i : ℕ) : ∃ n, i < (P n).length := by
  induction i with
  | zero =>
    obtain ⟨n, hn⟩ := hcov 0
    exact ⟨n, List.length_pos_of_mem hn⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (P n).toFinset
    rw [List.mem_toFinset] at hx
    obtain ⟨m, hm⟩ := hcov x
    refine ⟨max n m, ?_⟩
    obtain ⟨t, ht⟩ := prefix_mono hpre (le_max_left n m)
    have hxM : x ∈ P (max n m) := (prefix_mono hpre (le_max_right n m)).subset hm
    rw [← ht] at hxM
    have ht0 : t ≠ [] := by
      rintro rfl; simp at hxM; exact hx hxM
    have : 0 < t.length := List.length_pos_iff.2 ht0
    rw [← ht, List.length_append]
    omega

lemma get_stable {P : ℕ → List ℤ} (hpre : ∀ n, P n <+: P (n + 1)) {m n i : ℕ}
    (hm : i < (P m).length) (hn : i < (P n).length) : (P m)[i] = (P n)[i] := by
  rcases le_total m n with h | h
  · exact ((prefix_mono hpre h).getElem hm).symm ▸ rfl
  · exact ((prefix_mono hpre h).getElem hn) ▸ rfl

end E195Tree

namespace Erdos195
open E195Tree

/-- **Limit lemma (L), for arbitrary (stage-dependent) completion orders.** -/
theorem exists_perm_of_safe_chain (R : ℕ → ℤ → ℤ → Prop) (P : ℕ → List ℤ)
    (hsafe : ∀ n, Safe (R n) (P n)) (hnd : ∀ n, (P n).Nodup)
    (hpre : ∀ n, P n <+: P (n + 1)) (hcov : ∀ x : ℤ, ∃ n, x ∈ P n) :
    ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 := by
  classical
  have hub := len_unbounded hpre hcov
  choose N hN using hub
  let g : ℕ → ℤ := fun i => (P (N i))[i]'(hN i)
  have hg : ∀ n i (h : i < (P n).length), g i = (P n)[i] := fun n i h => get_stable hpre (hN i) h
  have ginj : Function.Injective g := by
    intro i j hij
    set n := max (N i) (N j)
    have hi : i < (P n).length :=
      lt_of_lt_of_le (hN i) ((prefix_mono hpre (le_max_left _ _)).length_le)
    have hj : j < (P n).length :=
      lt_of_lt_of_le (hN j) ((prefix_mono hpre (le_max_right _ _)).length_le)
    rw [hg n i hi, hg n j hj] at hij
    exact (List.Nodup.getElem_inj_iff (hnd n)).1 hij
  have gsurj : Function.Surjective g := by
    intro x
    obtain ⟨n, hn⟩ := hcov x
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hn
    exact ⟨i, hg n i hi⟩
  refine ⟨Equiv.ofBijective g ⟨ginj, gsurj⟩, ?_⟩
  rintro ⟨l, ⟨a, d, hAP⟩, hl⟩
  have hlen : l.length = 4 := by
    have : (l.map (Equiv.ofBijective g ⟨ginj, gsurj⟩)).length = 4 := by
      rcases hAP with h | h <;> rw [h] <;> simp
    simpa using this
  match l, hlen, hl, hAP with
  | [i, j, k, m], _, hl, hAP =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hl
    obtain ⟨⟨hij, hik, him⟩, ⟨hjk, hjm⟩, hkm, -⟩ := hl
    set n := N m
    have hm : m < (P n).length := hN m
    have hi : i < (P n).length := by omega
    have hj : j < (P n).length := by omega
    have hk : k < (P n).length := by omega
    have cl : ∀ p q (hp : p < (P n).length) (hq : q < (P n).length), p < q →
        compLt (R n) (P n) ((P n)[p]) ((P n)[q]) := by
      intro p q hp hq hpq
      refine Or.inl ⟨List.getElem_mem hp, List.getElem_mem hq, ?_⟩
      rw [List.Nodup.idxOf_getElem (hnd n), List.Nodup.idxOf_getElem (hnd n)]
      exact hpq
    have fi := hg n i hi
    have fj := hg n j hj
    have fk := hg n k hk
    have fm := hg n m hm
    have gne : g i ≠ g j := fun h => by have := ginj h; omega
    simp only [List.map_cons, List.map_nil] at hAP
    rcases hAP with h | h
    · simp [List.range_succ] at h
      obtain ⟨e0, e1, e2, e3⟩ := h
      replace e0 : g i = _ := e0
      replace e1 : g j = _ := e1
      replace e2 : g k = _ := e2
      replace e3 : g m = _ := e3
      have hd : d ≠ 0 := by rintro rfl; apply gne; rw [e0, e1]; simp
      apply hsafe n (g i) d hd
      refine ⟨?_, ?_, ?_⟩
      · rw [show g i + d = g j by rw [e0, e1] <;> ring, fi, fj]; exact cl i j hi hj hij
      · rw [show g i + d = g j by rw [e0, e1] <;> ring, show g i + 2 * d = g k by rw [e0, e2] <;> ring,
          fj, fk]; exact cl j k hj hk hjk
      · rw [show g i + 2 * d = g k by rw [e0, e2] <;> ring, show g i + 3 * d = g m by rw [e0, e3] <;> ring,
          fk, fm]; exact cl k m hk hm hkm
    · simp [List.range_succ] at h
      obtain ⟨e0, e1, e2, e3⟩ := h
      replace e0 : g i = _ := e0
      replace e1 : g j = _ := e1
      replace e2 : g k = _ := e2
      replace e3 : g m = _ := e3
      have hd : -d ≠ 0 := by
        intro h0; apply gne; rw [e0, e1]; have : d = 0 := by linarith
        subst this; simp
      apply hsafe n (g i) (-d) hd
      refine ⟨?_, ?_, ?_⟩
      · rw [show g i + -d = g j by rw [e0, e1] <;> ring, fi, fj]; exact cl i j hi hj hij
      · rw [show g i + -d = g j by rw [e0, e1] <;> ring, show g i + 2 * -d = g k by rw [e0, e2] <;> ring,
          fj, fk]; exact cl j k hj hk hjk
      · rw [show g i + 2 * -d = g k by rw [e0, e2] <;> ring, show g i + 3 * -d = g m by rw [e0, e3] <;> ring,
          fk, fm]; exact cl k m hk hm hkm

/-- **Tree limit lemma.** Nested tree-safe words (any witnesses, possibly varying with the stage)
covering `ℤ` give a bijection `ℕ ≃ ℤ` with no monotone 4-AP. -/
theorem exists_perm_of_tree_safe_chain (θ : ℕ → ℕ → ℤ → Bool) (P : ℕ → List ℤ)
    (hsafe : ∀ n, Safe (treeLt (θ n)) (P n)) (hnd : ∀ n, (P n).Nodup)
    (hpre : ∀ n, P n <+: P (n + 1)) (hcov : ∀ x : ℤ, ∃ n, x ∈ P n) :
    ∃ f : ℕ ≃ ℤ, ¬ HasMonotoneAP f 4 :=
  exists_perm_of_safe_chain (fun n => treeLt (θ n)) P hsafe hnd hpre hcov

end Erdos195

namespace Erdos195
open E195Tree

/-- **No finite closure under fourth terms (Astra tree Prop 5).** -/
theorem no_finite_fourth_term_closed (Q : List ℤ) (hQ : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y) :
    ∃ a b : ℤ, a ∈ Q ∧ b ∈ Q ∧ Q.idxOf a < Q.idxOf b ∧ 3 * b - 2 * a ∉ Q := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hQ
  have hne : Q.toFinset.Nonempty := ⟨x, List.mem_toFinset.2 hx⟩
  set A := Q.toFinset.min' hne
  set B := Q.toFinset.max' hne
  have hA : A ∈ Q := List.mem_toFinset.1 (Finset.min'_mem _ _)
  have hB : B ∈ Q := List.mem_toFinset.1 (Finset.max'_mem _ _)
  have lo : ∀ z ∈ Q, A ≤ z := fun z hz => Finset.min'_le _ z (List.mem_toFinset.2 hz)
  have hi : ∀ z ∈ Q, z ≤ B := fun z hz => Finset.le_max' _ z (List.mem_toFinset.2 hz)
  have hAB : A < B := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact lt_of_le_of_lt (lo x hx) (lt_of_lt_of_le h (hi y hy))
    · exact lt_of_le_of_lt (lo y hy) (lt_of_lt_of_le h (hi x hx))
  have hidx : Q.idxOf A ≠ Q.idxOf B := idx_ne hA (ne_of_lt hAB)
  rcases lt_or_gt_of_ne hidx with h | h
  · exact ⟨A, B, hA, hB, h, fun hm => by have := hi _ hm; linarith⟩
  · exact ⟨B, A, hB, hA, h, fun hm => by have := lo _ hm; linarith⟩

end Erdos195

namespace Erdos195
open E195Tree

/-- **Tree append criterion (Astra tree2 Thm 2).** -/
theorem tree_append_iff (P : List ℤ) (t : ℤ) (hP : ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) P)
    (ht : t ∉ P) :
    (∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) (P ++ [t])) ↔
      (∀ a b : ℤ, a ∈ P → b ∈ P → P.idxOf a < P.idxOf b → t = 2 * b - a → 3 * b - 2 * a ∈ P) ∧
      (∀ x a b : ℤ, x ∈ P → 2 * t - x ∉ P → 3 * t - 2 * x ∉ P →
          a ∈ P → b ∈ P → P.idxOf a < P.idxOf b → 2 * b - a ∉ P → 3 * b - 2 * a ∉ P →
          t ≠ 2 * b - a → t ≠ 3 * b - 2 * a →
          padicValInt 2 (b - a) = padicValInt 2 (t - x) →
          a % 2 ^ padicValInt 2 (b - a) = x % 2 ^ padicValInt 2 (b - a) →
          (bitOne b (padicValInt 2 (b - a)) ↔ bitOne t (padicValInt 2 (b - a)))) := by
  set Q := P ++ [t] with hQ
  have mem : ∀ z, z ∈ Q ↔ z ∈ P ∨ z = t := fun z => by simp [hQ]
  have idxP : ∀ z, z ∈ P → Q.idxOf z = P.idxOf z := fun z hz => List.idxOf_append_of_mem hz
  have idxt : Q.idxOf t = P.length := by
    rw [hQ, List.idxOf_append_of_notMem ht]; simp
  have ltl : ∀ z, z ∈ P → P.idxOf z < P.length := fun z hz => List.idxOf_lt_length_of_mem hz
  -- every member of Q has index ≤ length P
  have idxle : ∀ z, z ∈ Q → Q.idxOf z ≤ P.length := by
    intro z hz
    rcases (mem z).1 hz with h | rfl
    · rw [idxP z h]; exact (ltl z h).le
    · rw [idxt]
  -- first entry of an in-order pair of Q lies in P
  have firstP : ∀ a b, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b → a ∈ P := by
    intro a b ha hb i
    rcases (mem a).1 ha with h | rfl
    · exact h
    · rw [idxt] at i; have := idxle b hb; omega
  have nt2 : ∀ x, x ≠ t → 2 * t - x ≠ t := fun x hx h => hx (by linarith)
  have nt3 : ∀ x, x ≠ t → 3 * t - 2 * x ≠ t := fun x hx h => hx (by linarith)
  have neP : ∀ x, x ∈ P → x ≠ t := fun x hx h => ht (h ▸ hx)
  constructor
  · rintro hQs
    obtain ⟨h1, h2⟩ := (exists_treeLt_safe_iff Q).1 hQs
    refine ⟨fun a b ha hb i e => ?_, fun x a b hx n2x n3x ha hb i n2 n3 t2 t3 hk hr => ?_⟩
    · have hbt : Q.idxOf b < Q.idxOf (2 * b - a) := by
        rw [← e, idxt, idxP b hb]; exact ltl b hb
      have hab' : Q.idxOf a < Q.idxOf b := by rw [idxP a ha, idxP b hb]; exact i
      obtain ⟨m3, i3⟩ := h1 a b ((mem a).2 (Or.inl ha)) ((mem b).2 (Or.inl hb))
        ((mem _).2 (Or.inr e.symm)) hab' hbt
      rcases (mem _).1 m3 with h | h
      · exact h
      · rw [h, ← e] at i3; exact absurd i3 (lt_irrefl _)
    · have c := h2 a b x t ((mem a).2 (Or.inl ha)) ((mem b).2 (Or.inl hb))
        (by rw [idxP a ha, idxP b hb]; exact i)
        (by rw [mem]; rintro (h | h); exact n2 h; exact t2 h.symm)
        (by rw [mem]; rintro (h | h); exact n3 h; exact t3 h.symm)
        ((mem x).2 (Or.inl hx)) ((mem t).2 (Or.inr rfl))
        (by rw [idxP x hx, idxt]; exact ltl x hx)
        (by rw [mem]; rintro (h | h); exact n2x h; exact nt2 x (neP x hx) h)
        (by rw [mem]; rintro (h | h); exact n3x h; exact nt3 x (neP x hx) h)
        hk hr
      exact c
  · rintro ⟨c1, c2⟩
    obtain ⟨h1, h2⟩ := (exists_treeLt_safe_iff P).1 hP
    apply (exists_treeLt_safe_iff Q).2
    refine ⟨fun a b ha hb hc i1 i2 => ?_, ?_⟩
    · have aP := firstP a b ha hb i1
      have bP := firstP b _ hb hc i2
      rw [idxP a aP, idxP b bP] at i1
      rw [idxP b bP] at i2
      rcases (mem _).1 hc with cP | ct
      · rw [idxP _ cP] at i2
        obtain ⟨m3, i3⟩ := h1 a b aP bP cP i1 i2
        refine ⟨(mem _).2 (Or.inl m3), ?_⟩
        rw [idxP _ m3, idxP _ cP]; exact i3
      · have m3 := c1 a b aP bP i1 ct.symm
        refine ⟨(mem _).2 (Or.inl m3), ?_⟩
        rw [idxP _ m3, ct, idxt]; exact ltl _ m3
    · intro a b a' b' ha hb i n2 n3 ha' hb' i' n2' n3' hk hr
      have aP := firstP a b ha hb i
      have aP' := firstP a' b' ha' hb' i'
      have n2P : 2 * b - a ∉ P := fun h => n2 ((mem _).2 (Or.inl h))
      have n3P : 3 * b - 2 * a ∉ P := fun h => n3 ((mem _).2 (Or.inl h))
      have n2P' : 2 * b' - a' ∉ P := fun h => n2' ((mem _).2 (Or.inl h))
      have n3P' : 3 * b' - 2 * a' ∉ P := fun h => n3' ((mem _).2 (Or.inl h))
      have t2 : t ≠ 2 * b - a := fun h => n2 ((mem _).2 (Or.inr h.symm))
      have t3 : t ≠ 3 * b - 2 * a := fun h => n3 ((mem _).2 (Or.inr h.symm))
      have t2' : t ≠ 2 * b' - a' := fun h => n2' ((mem _).2 (Or.inr h.symm))
      have t3' : t ≠ 3 * b' - 2 * a' := fun h => n3' ((mem _).2 (Or.inr h.symm))
      rcases (mem b).1 hb with bP | rfl <;> rcases (mem b').1 hb' with bP' | rfl
      · rw [idxP a aP, idxP b bP] at i
        rw [idxP a' aP', idxP b' bP'] at i'
        exact h2 a b a' b' aP bP i n2P n3P aP' bP' i' n2P' n3P' hk hr
      · rw [idxP a aP, idxP b bP] at i
        exact c2 a' a b aP' (by rw [two_mul] at n2'; simpa [two_mul] using n2P')
          n3P' aP bP i n2P n3P t2 t3 hk hr
      · rw [idxP a' aP', idxP b' bP'] at i'
        have hr' : a' % 2 ^ padicValInt 2 (b' - a') = a % 2 ^ padicValInt 2 (b' - a') := by
          rw [← hk]; exact hr.symm
        rw [hk]
        exact (c2 a a' b' aP n2P n3P aP' bP' i' n2P' n3P' t2' t3' hk.symm hr').symm
      · exact Iff.rfl

end Erdos195

namespace Erdos195
open E195Tree

/-- **Residue-class extremal pairs are open (Astra tree8 Thm 1).** -/
theorem residue_extremal_open (Q : List ℤ) (m : ℕ) (r a b : ℤ) (ha : a ∈ Q) (hb : b ∈ Q)
    (har : a % 2 ^ m = r % 2 ^ m) (hbr : b % 2 ^ m = r % 2 ^ m)
    (hext : (∀ x ∈ Q, x % 2 ^ m = r % 2 ^ m → x ≤ b) ∨ (∀ x ∈ Q, x % 2 ^ m = r % 2 ^ m → b ≤ x))
    (hi : Q.idxOf a < Q.idxOf b) :
    2 * b - a ∉ Q ∧ 3 * b - 2 * a ∉ Q := by
  have hab : a ≠ b := ne_of_idx hi
  have hd : (2 : ℤ) ^ m ∣ b - a := by
    have := Int.ModEq.dvd (show a ≡ b [ZMOD 2 ^ m] from har.trans hbr.symm); exact this
  have c2 : (2 * b - a) % 2 ^ m = r % 2 ^ m := by
    rw [← hbr]; exact (emod_eq_of_dvd (by rw [show b - (2 * b - a) = -(b - a) by ring]; exact (dvd_neg).2 hd))
  have c3 : (3 * b - 2 * a) % 2 ^ m = r % 2 ^ m := by
    rw [← hbr]; exact (emod_eq_of_dvd (by rw [show b - (3 * b - 2 * a) = -(2 * (b - a)) by ring]; exact (dvd_neg).2 (hd.mul_left 2)))
  rcases hext with h | h
  · have hle := h a ha har
    have hlt : a < b := lt_of_le_of_ne hle hab
    exact ⟨fun hm => by have := h _ hm c2; linarith, fun hm => by have := h _ hm c3; linarith⟩
  · have hle := h a ha har
    have hlt : b < a := lt_of_le_of_ne hle (Ne.symm hab)
    exact ⟨fun hm => by have := h _ hm c2; linarith, fun hm => by have := h _ hm c3; linarith⟩

lemma treeLt_asymm (θ : ℕ → ℤ → Bool) {x y : ℤ} (h : treeLt θ x y) : ¬ treeLt θ y x :=
  fun h' => (treeLt_trans θ h h').1 rfl

/-- **Extremum of a residue class is ≺-below all earlier members (Astra tree8 Cor 2).** -/
theorem residue_extremum_below (θ : ℕ → ℤ → Bool) (Q : List ℤ) (hS : Safe (treeLt θ) Q)
    (m : ℕ) (r a b : ℤ) (ha : a ∈ Q) (hb : b ∈ Q)
    (har : a % 2 ^ m = r % 2 ^ m) (hbr : b % 2 ^ m = r % 2 ^ m)
    (hext : (∀ x ∈ Q, x % 2 ^ m = r % 2 ^ m → x ≤ b) ∨ (∀ x ∈ Q, x % 2 ^ m = r % 2 ^ m → b ≤ x))
    (hi : Q.idxOf a < Q.idxOf b) : treeLt θ b a := by
  obtain ⟨n2, n3⟩ := residue_extremal_open Q m r a b ha hb har hbr hext hi
  have hab : a ≠ b := ne_of_idx hi
  have h2 := ((treeLt_safe_iff θ Q).1 hS).2 a b ha hb hi n2 n3
  have hn : ¬ treeLt θ a b := (not_treeLt_iff θ hab).2 h2
  rcases treeLt_total θ hab with h | h
  · exact absurd h hn
  · exact h

lemma val_mul_three {d : ℤ} (hd : d ≠ 0) : padicValInt 2 (3 * d) = padicValInt 2 d := by
  rw [padicValInt.mul (by norm_num) hd]
  have : padicValInt 2 (3 : ℤ) = 0 := padicValInt.eq_zero_of_not_dvd (by decide)
  omega

/-- **The maximal pair level is attained by an open pair (Astra tree8 Thm 4).** -/
theorem max_level_open (Q : List ℤ) (x y : ℤ) (hx : x ∈ Q) (hy : y ∈ Q) (hxy : x ≠ y)
    (hK : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → padicValInt 2 (b - a) ≤ padicValInt 2 (y - x)) :
    ∃ a b : ℤ, a ∈ Q ∧ b ∈ Q ∧ Q.idxOf a < Q.idxOf b ∧ 2 * b - a ∉ Q ∧ 3 * b - 2 * a ∉ Q ∧
      padicValInt 2 (b - a) = padicValInt 2 (y - x) := by
  have key : ∀ a b, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b →
      padicValInt 2 (b - a) = padicValInt 2 (y - x) →
      ∃ a b : ℤ, a ∈ Q ∧ b ∈ Q ∧ Q.idxOf a < Q.idxOf b ∧ 2 * b - a ∉ Q ∧ 3 * b - 2 * a ∉ Q ∧
        padicValInt 2 (b - a) = padicValInt 2 (y - x) := by
    intro a b ha hb i hv
    have hab : a ≠ b := ne_of_idx i
    have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    refine ⟨a, b, ha, hb, i, fun hm => ?_, fun hm => ?_, hv⟩
    · have h1 := hK a ha _ hm (by intro h; apply hab; linarith)
      rw [show 2 * b - a - a = 2 * (b - a) by ring, val_two_mul hd] at h1
      omega
    · have h1 := hK b hb _ hm (by intro h; apply hab; linarith)
      rw [show 3 * b - 2 * a - b = 2 * (b - a) by ring, val_two_mul hd] at h1
      omega
  rcases lt_or_gt_of_ne (idx_ne hx hxy) with i | i
  · exact key x y hx hy i rfl
  · exact key y x hy hx i (padicValInt_sub_comm _ _)

/-- **Bounded open levels iff distinct residues mod `2^K` (Astra tree8 Cor 5).** -/
theorem bounded_open_level_iff (Q : List ℤ) (K : ℕ) :
    (∀ a b : ℤ, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b → 2 * b - a ∉ Q → 3 * b - 2 * a ∉ Q →
        padicValInt 2 (b - a) < K) ↔
      (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ¬ (2 : ℤ) ^ K ∣ b - a) := by
  constructor
  · intro h a ha b hb hab hdvd
    classical
    -- choose a pair of maximal level
    set T := (Q.toFinset ×ˢ Q.toFinset).filter (fun p : ℤ × ℤ => p.1 ≠ p.2) with hT
    have hne : T.Nonempty := ⟨(a, b), by simp [hT, ha, hb, hab]⟩
    obtain ⟨p, hpT, hpmax⟩ := Finset.exists_max_image T (fun p : ℤ × ℤ => padicValInt 2 (p.2 - p.1)) hne
    simp only [hT, Finset.mem_filter, Finset.mem_product, List.mem_toFinset] at hpT
    obtain ⟨⟨hp1, hp2⟩, hp12⟩ := hpT
    obtain ⟨a', b', ha', hb', i', n2, n3, hv⟩ := max_level_open Q p.1 p.2 hp1 hp2 hp12
      (fun u hu v hv huv => hpmax (u, v) (by simp [hT, hu, hv, huv]))
    have hlt := h a' b' ha' hb' i' n2 n3
    have hab' := hpmax (a, b) (by simp [hT, ha, hb, hab])
    have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    have := le_val_of_dvd hd hdvd
    simp only at hab'
    omega
  · intro h a b ha hb i _ _
    by_contra hc
    push Not at hc
    exact h a ha b hb (ne_of_idx i) (dvd_of_le_val hc)

/-- Cardinality consequence of Cor 5. -/
theorem card_le_of_distinct_mod (Q : List ℤ) (hQ : Q.Nodup) (K : ℕ)
    (h : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ¬ (2 : ℤ) ^ K ∣ b - a) : Q.length ≤ 2 ^ K := by
  classical
  have hp : (0 : ℤ) < 2 ^ K := by positivity
  have hinj : Set.InjOn (fun x : ℤ => x % 2 ^ K) (Q.toFinset : Set ℤ) := by
    intro x hx y hy hxy
    by_contra hne
    simp only [Finset.mem_coe, List.mem_toFinset] at hx hy
    exact h x hx y hy hne (Int.ModEq.dvd hxy)
  have hmaps : Set.MapsTo (fun x : ℤ => x % 2 ^ K) (Q.toFinset : Set ℤ)
      (Finset.Ico (0 : ℤ) (2 ^ K) : Set ℤ) := by
    intro x _
    simp only [Finset.coe_Ico, Set.mem_Ico]
    exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [List.toFinset_card_of_nodup hQ, Int.card_Ico, sub_zero] at this
  have e : ((2 : ℤ) ^ K).toNat = 2 ^ K := by
    rw [show (2 : ℤ) ^ K = ((2 ^ K : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  omega

end Erdos195

namespace Erdos195
open E195Tree

/-- **Closure-demand hitting bound, disjoint-demand version (Astra tree7 Thm 4).** -/
theorem closure_demand_disjoint (Q : List ℤ) (hQ : ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) Q)
    (V : Finset ℤ) (n : ℕ) (a b a' b' : Fin n → ℤ) (D : Fin n → Finset ℤ)
    (hD : ∀ i, D i = {2 * b i - a i, 3 * b i - 2 * a i, 2 * b' i - a' i, 3 * b' i - 2 * a' i})
    (hmem : ∀ i, a i ∈ Q ∧ b i ∈ Q ∧ a' i ∈ Q ∧ b' i ∈ Q)
    (hord : ∀ i, Q.idxOf (a i) < Q.idxOf (b i) ∧ Q.idxOf (a' i) < Q.idxOf (b' i))
    (hlev : ∀ i, padicValInt 2 (b i - a i) = padicValInt 2 (b' i - a' i))
    (hres : ∀ i, a i % 2 ^ padicValInt 2 (b i - a i) = a' i % 2 ^ padicValInt 2 (b i - a i))
    (hconf : ∀ i, ¬ (bitOne (b i) (padicValInt 2 (b i - a i)) ↔
      bitOne (b' i) (padicValInt 2 (b i - a i))))
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (hV : ∀ i, Disjoint (D i) V) :
    n ≤ (Q.toFinset \ V).card := by
  classical
  obtain ⟨-, h2⟩ := (exists_treeLt_safe_iff Q).1 hQ
  have hit : ∀ i, ∃ z, z ∈ D i ∧ z ∈ Q := by
    intro i
    obtain ⟨m1, m2, m3, m4⟩ := hmem i
    by_contra hc
    push Not at hc
    have nz : ∀ z, z ∈ D i → z ∉ Q := hc
    rw [hD i] at nz
    apply hconf i
    exact h2 _ _ _ _ m1 m2 (hord i).1 (nz _ (by simp)) (nz _ (by simp)) m3 m4 (hord i).2
      (nz _ (by simp)) (nz _ (by simp)) (hlev i) (hres i)
  choose f hfD hfQ using hit
  have finj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj i j hne) (hfD i) (hij ▸ hfD j)
  have hsub : Finset.univ.image f ⊆ Q.toFinset \ V := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 (hfQ i),
      fun hv => Finset.disjoint_left.1 (hV i) (hfD i) hv⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ finj, Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- **Bottom insertion, safety of the append (Astra tree6 Thm 3, second part).** -/
theorem bottom_insert_safe (θ : ℕ → ℤ → Bool) (P : List ℤ) (t : ℤ) (hP : Safe (treeLt θ) P)
    (ht : t ∉ P) (hbelow : ∀ a ∈ P, treeLt θ t a)
    (hap : ∀ a b : ℤ, a ∈ P → b ∈ P → P.idxOf a < P.idxOf b → t = 2 * b - a → 3 * b - 2 * a ∈ P) :
    Safe (treeLt θ) (P ++ [t]) := by
  set Q := P ++ [t] with hQ
  have mem : ∀ z, z ∈ Q ↔ z ∈ P ∨ z = t := fun z => by simp [hQ]
  have idxP : ∀ z, z ∈ P → Q.idxOf z = P.idxOf z := fun z hz => List.idxOf_append_of_mem hz
  have idxt : Q.idxOf t = P.length := by
    rw [hQ, List.idxOf_append_of_notMem ht]; simp
  have ltl : ∀ z, z ∈ P → P.idxOf z < P.length := fun z hz => List.idxOf_lt_length_of_mem hz
  have idxle : ∀ z, z ∈ Q → Q.idxOf z ≤ P.length := by
    intro z hz
    rcases (mem z).1 hz with h | rfl
    · rw [idxP z h]; exact (ltl z h).le
    · rw [idxt]
  have firstP : ∀ a b, a ∈ Q → b ∈ Q → Q.idxOf a < Q.idxOf b → a ∈ P := by
    intro a b ha hb i
    rcases (mem a).1 ha with h | rfl
    · exact h
    · rw [idxt] at i; have := idxle b hb; omega
  obtain ⟨h1, h2⟩ := (treeLt_safe_iff θ P).1 hP
  apply (treeLt_safe_iff θ Q).2
  refine ⟨fun a b ha hb hc i1 i2 => ?_, fun a b ha hb i n2 n3 => ?_⟩
  · have aP := firstP a b ha hb i1
    have bP := firstP b _ hb hc i2
    rw [idxP a aP, idxP b bP] at i1
    rw [idxP b bP] at i2
    rcases (mem _).1 hc with cP | ct
    · rw [idxP _ cP] at i2
      obtain ⟨m3, i3⟩ := h1 a b aP bP cP i1 i2
      refine ⟨(mem _).2 (Or.inl m3), ?_⟩
      rw [idxP _ m3, idxP _ cP]; exact i3
    · have m3 := hap a b aP bP i1 ct.symm
      refine ⟨(mem _).2 (Or.inl m3), ?_⟩
      rw [idxP _ m3, ct, idxt]; exact ltl _ m3
  · have aP := firstP a b ha hb i
    rcases (mem b).1 hb with bP | rfl
    · rw [idxP a aP, idxP b bP] at i
      exact h2 a b aP bP i (fun h => n2 ((mem _).2 (Or.inl h))) (fun h => n3 ((mem _).2 (Or.inl h)))
    · have hne : a ≠ b := fun h => ht (h ▸ aP)
      exact (not_treeLt_iff θ hne).1 (treeLt_asymm θ (hbelow a aP))

/-- **Bottom-insertion criterion (Astra tree6 Thm 3, first part).** -/
theorem bottom_insert_iff (P : List ℤ) (t : ℤ) (ht : t ∉ P) :
    (∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) P ∧ ∀ a ∈ P, treeLt θ t a) ↔
      ((∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) P) ∧
        ∀ a ∈ P, ∀ x y : ℤ, x ∈ P → y ∈ P → P.idxOf x < P.idxOf y → 2 * y - x ∉ P →
          3 * y - 2 * x ∉ P → padicValInt 2 (y - x) = padicValInt 2 (a - t) →
          x % 2 ^ padicValInt 2 (y - x) = t % 2 ^ padicValInt 2 (y - x) →
          (bitOne y (padicValInt 2 (y - x)) ↔ bitOne t (padicValInt 2 (y - x)))) := by
  constructor
  · rintro ⟨θ, hS, hb⟩
    refine ⟨⟨θ, hS⟩, fun a ha x y hx hy i n2 n3 hk hr => ?_⟩
    have c := ((treeLt_safe_iff θ P).1 hS).2 x y hx hy i n2 n3
    obtain ⟨-, c'⟩ := hb a ha
    rw [← hk, ← hr] at c'
    exact c.symm.trans c'.symm
  · rintro ⟨⟨θ, hS⟩, hc⟩
    classical
    let θ' : ℕ → ℤ → Bool := fun k r =>
      if (∃ a ∈ P, padicValInt 2 (a - t) = k ∧ t % 2 ^ k = r) then decide (bitOne t k) else θ k r
    obtain ⟨h1, h2⟩ := (treeLt_safe_iff θ P).1 hS
    refine ⟨θ', (treeLt_safe_iff θ' P).2 ⟨h1, fun x y hx hy i n2 n3 => ?_⟩, fun a ha => ?_⟩
    · simp only [θ']
      split_ifs with hif
      · obtain ⟨a, ha, hk, hr⟩ := hif
        have := hc a ha x y hx hy i n2 n3 hk.symm hr.symm
        simp only [decide_eq_true_eq]
        exact this.symm
      · exact h2 x y hx hy i n2 n3
    · have hne : t ≠ a := fun h => ht (h ▸ ha)
      refine ⟨hne, ?_⟩
      have e : θ' (padicValInt 2 (a - t)) (t % 2 ^ padicValInt 2 (a - t)) =
          decide (bitOne t (padicValInt 2 (a - t))) := if_pos ⟨a, ha, rfl, rfl⟩
      rw [e, decide_eq_true_eq]

end Erdos195

namespace E195Tree
open Erdos195

/-- `ν₂(u + v) = ν₂ u` when `2^(ν₂ u + 1) ∣ v`, `u ≠ 0`. -/
lemma val_add_of_dvd {u v : ℤ} (hu : u ≠ 0) (hv : (2 : ℤ) ^ (padicValInt 2 u + 1) ∣ v) :
    padicValInt 2 (u + v) = padicValInt 2 u := by
  set p := padicValInt 2 u with hp
  have hv' : (2 : ℤ) ^ p ∣ v := (pow_dvd_pow 2 (Nat.le_succ _)).trans hv
  have hnd : ¬ (2 : ℤ) ^ (p + 1) ∣ u := fun h => by
    have := le_val_of_dvd hu h; omega
  have huv : u + v ≠ 0 := by
    intro h0; apply hnd
    have e : u = -v := by linarith
    have : (2 : ℤ) ^ (p + 1) ∣ -v := (dvd_neg).2 hv
    rwa [← e] at this
  apply le_antisymm
  · by_contra hc
    apply hnd
    have h1 := dvd_of_le_val (d := u + v) (n := p + 1) (by omega)
    have := dvd_sub h1 hv
    rwa [show u + v - v = u by ring] at this
  · exact le_val_of_dvd huv (dvd_add (two_pow_val_dvd u) hv')

end E195Tree

namespace Erdos195
open E195Tree

/-- **Node of the fourth term `3b − 2a` relative to other entries (Astra tree9 Thm 1).** -/
theorem fourth_term_node (a b : ℤ) (hab : a ≠ b) :
    (padicValInt 2 ((3 * b - 2 * a) - a) = padicValInt 2 (b - a) ∧
      (bitOne (3 * b - 2 * a) (padicValInt 2 (b - a)) ↔ bitOne b (padicValInt 2 (b - a)))) ∧
    (padicValInt 2 ((3 * b - 2 * a) - b) = padicValInt 2 (b - a) + 1 ∧
      (3 * b - 2 * a) % 2 ^ (padicValInt 2 (b - a) + 1) = b % 2 ^ (padicValInt 2 (b - a) + 1)) ∧
    (∀ x : ℤ, x ≠ b → (2 : ℤ) ^ padicValInt 2 (b - x) ∣ a - x →
      padicValInt 2 ((3 * b - 2 * a) - x) = padicValInt 2 (b - x) ∧
      (bitOne (3 * b - 2 * a) (padicValInt 2 (b - x)) ↔ bitOne b (padicValInt 2 (b - x)))) ∧
    (∀ x : ℤ, x ≠ a → padicValInt 2 (a - x) + 1 < padicValInt 2 (b - x) →
      padicValInt 2 ((3 * b - 2 * a) - x) = padicValInt 2 (a - x) + 1) := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  -- generic: if 2^p ∣ a - x, x ≠ b, then c ≡ b mod 2^(p+1) with p = ν(b - x)
  have gen : ∀ x : ℤ, x ≠ b → (2 : ℤ) ^ padicValInt 2 (b - x) ∣ a - x →
      padicValInt 2 ((3 * b - 2 * a) - x) = padicValInt 2 (b - x) ∧
      (bitOne (3 * b - 2 * a) (padicValInt 2 (b - x)) ↔ bitOne b (padicValInt 2 (b - x))) := by
    intro x hxb hdiv
    have hbx : b - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxb)
    have h2 : (2 : ℤ) ^ (padicValInt 2 (b - x) + 1) ∣ (3 * b - 2 * a) - b := by
      rw [show (3 * b - 2 * a) - b = 2 * ((b - x) - (a - x)) by ring, pow_succ, mul_comm _ (2 : ℤ)]
      exact mul_dvd_mul_left 2 (dvd_sub (two_pow_val_dvd _) hdiv)
    refine ⟨?_, ?_⟩
    · rw [show (3 * b - 2 * a) - x = (b - x) + ((3 * b - 2 * a) - b) by ring]
      exact val_add_of_dvd hbx h2
    · unfold bitOne
      rw [digit_eq_of_dvd (x := b) (y := 3 * b - 2 * a) h2]
  refine ⟨?_, ?_, gen, ?_⟩
  · have := gen a hab (by simp)
    exact this
  · refine ⟨?_, ?_⟩
    · rw [show (3 * b - 2 * a) - b = 2 * (b - a) by ring, val_two_mul hd]
    · have h : (2 : ℤ) ^ (padicValInt 2 (b - a) + 1) ∣ b - (3 * b - 2 * a) := by
        rw [show b - (3 * b - 2 * a) = -(2 * (b - a)) by ring, pow_succ, mul_comm _ (2 : ℤ)]
        exact (dvd_neg).2 (mul_dvd_mul_left 2 (two_pow_val_dvd _))
      exact emod_eq_of_dvd h
  · intro x hxa hlt
    have e : (3 * b - 2 * a) - x = 2 * (x - a) + 3 * (b - x) := by ring
    have hxa' : x - a ≠ 0 := sub_ne_zero.mpr hxa
    have v1 : padicValInt 2 (2 * (x - a)) = padicValInt 2 (a - x) + 1 := by
      rw [val_two_mul hxa', padicValInt_sub_comm]
    rw [e, val_add_of_dvd (mul_ne_zero two_ne_zero hxa') ?_, v1]
    · rw [v1]
      exact (dvd_of_le_val (d := b - x) (by omega)).mul_left 3

/-- **Isolated minimum completion (Astra tree9 Thm 4).** -/
theorem isolated_min_completion (θ : ℕ → ℤ → Bool) (P : List ℤ) (a b : ℤ)
    (hP : Safe (treeLt θ) P) (hb : b ∈ P) (hab : a ≠ b)
    (hmin : ∀ x ∈ P, x ≠ b → treeLt θ b x)
    (hiso : ∀ x ∈ P, x ≠ b → ¬ (2 : ℤ) ^ (padicValInt 2 (b - a) + 1) ∣ x - b)
    (hno : ∀ u v : ℤ, u ∈ P → v ∈ P → P.idxOf u < P.idxOf v → 3 * b - 2 * a ≠ 2 * v - u) :
    Safe (treeLt (fun k r => if k = padicValInt 2 (b - a) + 1 ∧ r = b % 2 ^ (padicValInt 2 (b - a) + 1)
        then decide ((3 * b - 2 * a) / 2 ^ (padicValInt 2 (b - a) + 1) % 2 = 1) else θ k r))
      (P ++ [3 * b - 2 * a]) := by
  set K := padicValInt 2 (b - a) + 1 with hK
  set c := 3 * b - 2 * a with hc
  set θ' : ℕ → ℤ → Bool := fun k r => if k = K ∧ r = b % 2 ^ K
    then decide (c / 2 ^ K % 2 = 1) else θ k r with hθ'
  obtain ⟨-, ⟨hcb, hcres⟩, gen, -⟩ := fourth_term_node a b hab
  rw [← hK, ← hc] at hcb hcres
  have hd : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hdivc : (2 : ℤ) ^ K ∣ c - b := by
    rw [hc, show 3 * b - 2 * a - b = 2 * (b - a) by ring, hK, pow_succ, mul_comm _ (2 : ℤ)]
    exact mul_dvd_mul_left 2 (two_pow_val_dvd _)
  have hcneb : c ≠ b := by intro h; apply hab; rw [hc] at h; linarith
  have hcP : c ∉ P := fun h => hiso c h hcneb hdivc
  -- 1. P is θ'-safe
  obtain ⟨h1, h2⟩ := (treeLt_safe_iff θ P).1 hP
  have hP' : Safe (treeLt θ') P := by
    refine (treeLt_safe_iff θ' P).2 ⟨h1, fun x y hx hy i n2 n3 => ?_⟩
    have hxy : x ≠ y := ne_of_idx i
    have hne : ¬ (padicValInt 2 (y - x) = K ∧ x % 2 ^ padicValInt 2 (y - x) = b % 2 ^ K) := by
      rintro ⟨hk, hr⟩
      rw [hk] at hr
      have hxb : (2 : ℤ) ^ K ∣ x - b := Int.ModEq.dvd hr.symm
      have hxb' : x = b := by
        by_contra h; exact hiso x hx h hxb
      have hyx : (2 : ℤ) ^ K ∣ y - x := by rw [← hk]; exact two_pow_val_dvd _
      have hyb : y = b := by
        by_contra h
        exact hiso y hy h (by rw [show y - b = (y - x) + (x - b) by ring]; exact dvd_add hyx hxb)
      exact hxy (hxb'.trans hyb.symm)
    simp only [hθ']
    rw [if_neg hne]
    exact h2 x y hx hy i n2 n3
  -- 2. c is θ'-below every letter
  have hbelow : ∀ x ∈ P, treeLt θ' c x := by
    intro x hx
    have hxc : c ≠ x := fun h => hcP (h ▸ hx)
    refine ⟨hxc, ?_⟩
    by_cases hxb : x = b
    · subst hxb
      have hk : padicValInt 2 (x - c) = K := by rw [padicValInt_sub_comm]; exact hcb
      rw [hk]
      have e : θ' K (c % 2 ^ K) = decide (c / 2 ^ K % 2 = 1) := if_pos ⟨rfl, hcres⟩
      rw [e, decide_eq_true_eq]; rfl
    · have hp : padicValInt 2 (b - x) < K := by
        by_contra hge
        push Not at hge
        exact hiso x hx hxb (by
          rw [show x - b = -(b - x) by ring]; exact (dvd_neg).2 (dvd_of_le_val hge))
      have hdiv : (2 : ℤ) ^ padicValInt 2 (b - x) ∣ a - x := by
        rw [show a - x = (b - x) - (b - a) by ring]
        exact dvd_sub (two_pow_val_dvd _) (dvd_of_le_val (by omega))
      obtain ⟨hv, hbit⟩ := gen x hxb hdiv
      have hv' : padicValInt 2 (x - c) = padicValInt 2 (x - b) := by
        rw [padicValInt_sub_comm, hv, padicValInt_sub_comm]
      rw [hv']
      rw [padicValInt_sub_comm x b]
      set p := padicValInt 2 (b - x) with hpdef
      have hres : c % 2 ^ p = b % 2 ^ p :=
        (emod_eq_of_dvd ((pow_dvd_pow 2 hp.le).trans hdivc)).symm
      have hθ : θ' p (c % 2 ^ p) = θ p (c % 2 ^ p) := if_neg (fun h => by omega)
      rw [hθ, hres, hbit]
      have hm := (hmin x hx hxb).2
      rw [padicValInt_sub_comm x b] at hm
      exact hm
  exact bottom_insert_safe θ' P c hP' hcP hbelow
    (fun u v hu hv i e => absurd e (hno u v hu hv i))

end Erdos195

namespace Erdos195
open E195Tree

/-- **Exterior records (Astra tree5 Thm 1).** -/
theorem exterior_record (θ : ℕ → ℤ → Bool) (P : List ℤ) (hP : Safe (treeLt θ) P) (K : ℕ)
    (hK : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → padicValInt 2 (b - a) < K) (p : ℤ) (hp : p ∈ P)
    (hmin : ∀ a ∈ P, a ≠ p → treeLt θ p a) (w : ℤ)
    (hw : w % 2 ^ (K + 1) = (p + 2 ^ K) % 2 ^ (K + 1))
    (hw2 : ∀ a b : ℤ, a ∈ P → b ∈ P → P.idxOf a < P.idxOf b → w ≠ 2 * b - a) :
    Safe (treeLt (fun k r => if k = K ∧ r = p % 2 ^ K then !decide (p / 2 ^ K % 2 = 1) else θ k r))
        (P ++ [w]) ∧
      ∀ a ∈ P, treeLt (fun k r => if k = K ∧ r = p % 2 ^ K then !decide (p / 2 ^ K % 2 = 1)
        else θ k r) w a := by
  set θ' : ℕ → ℤ → Bool := fun k r => if k = K ∧ r = p % 2 ^ K then !decide (p / 2 ^ K % 2 = 1)
    else θ k r with hθ'
  -- valuation of w - p
  have hd1 : (2 : ℤ) ^ (K + 1) ∣ (p + 2 ^ K) - w := Int.ModEq.dvd hw
  have hdK : (2 : ℤ) ^ K ∣ w - p := by
    have : (2 : ℤ) ^ K ∣ (p + 2 ^ K) - w := (pow_dvd_pow 2 (Nat.le_succ K)).trans hd1
    rw [show w - p = 2 ^ K - ((p + 2 ^ K) - w) by ring]
    exact dvd_sub (dvd_refl _) this
  have hndK : ¬ (2 : ℤ) ^ (K + 1) ∣ w - p := by
    intro h
    have : (2 : ℤ) ^ (K + 1) ∣ 2 ^ K := by
      rw [show (2 : ℤ) ^ K = (w - p) + ((p + 2 ^ K) - w) by ring]; exact dvd_add h hd1
    have := Int.le_of_dvd (by positivity) this
    rw [pow_succ] at this
    have : (0 : ℤ) < 2 ^ K := by positivity
    linarith
  have hwp : w ≠ p := by intro h; apply hndK; rw [h, sub_self]; exact dvd_zero _
  have hwpz : w - p ≠ 0 := sub_ne_zero.mpr hwp
  have hvK : padicValInt 2 (w - p) = K := by
    apply le_antisymm
    · by_contra hc; exact hndK (dvd_of_le_val (by omega))
    · exact le_val_of_dvd hwpz hdK
  have hwP : w ∉ P := fun h => by have := hK p hp w h (Ne.symm hwp); omega
  -- P is θ'-safe
  obtain ⟨h1, h2⟩ := (treeLt_safe_iff θ P).1 hP
  have hP' : Safe (treeLt θ') P := by
    refine (treeLt_safe_iff θ' P).2 ⟨h1, fun x y hx hy i n2 n3 => ?_⟩
    have hlt := hK x hx y hy (ne_of_idx i)
    have e : θ' (padicValInt 2 (y - x)) (x % 2 ^ padicValInt 2 (y - x)) =
        θ (padicValInt 2 (y - x)) (x % 2 ^ padicValInt 2 (y - x)) := if_neg (fun h => by omega)
    rw [e]; exact h2 x y hx hy i n2 n3
  have hbelow : ∀ a ∈ P, treeLt θ' w a := by
    intro x hx
    refine ⟨fun h => hwP (h ▸ hx), ?_⟩
    by_cases hxp : x = p
    · subst hxp
      have hk : padicValInt 2 (x - w) = K := by rw [padicValInt_sub_comm]; exact hvK
      rw [hk]
      have hres : w % 2 ^ K = x % 2 ^ K := (emod_eq_of_dvd hdK).symm
      have e : θ' K (w % 2 ^ K) = !decide (x / 2 ^ K % 2 = 1) := if_pos ⟨rfl, hres⟩
      rw [e]
      have dn := bit_ne (Ne.symm hwp)
      rw [hvK] at dn
      unfold bitOne at dn ⊢
      cases h : decide (x / 2 ^ K % 2 = 1) <;> simp_all
    · set j := padicValInt 2 (x - p) with hj
      have hjK : j < K := hK p hp x hx (Ne.symm hxp)
      have hxpz : x - p ≠ 0 := sub_ne_zero.mpr hxp
      have hdj : (2 : ℤ) ^ (j + 1) ∣ p - w := by
        rw [show p - w = -(w - p) by ring]; exact (dvd_neg).2 ((pow_dvd_pow 2 (by omega)).trans hdK)
      have hv : padicValInt 2 (x - w) = j := by
        rw [show x - w = (x - p) + (p - w) by ring, val_add_of_dvd hxpz hdj]
      rw [hv]
      have hres : w % 2 ^ j = p % 2 ^ j :=
        (emod_eq_of_dvd ((pow_dvd_pow 2 (Nat.le_succ j)).trans hdj))
      have e : θ' j (w % 2 ^ j) = θ j (w % 2 ^ j) := if_neg (fun h => by omega)
      rw [e, hres]
      have hm := (hmin x hx hxp).2
      rw [← hj] at hm
      unfold bitOne at hm ⊢
      rw [digit_eq_of_dvd (x := w) (y := p) hdj]
      exact hm
  exact ⟨bottom_insert_safe θ' P w hP' hwP hbelow (fun a b ha hb i e => absurd e (hw2 a b ha hb i)),
    hbelow⟩

/-- **Astra tree5 Prop 3.** In a tree-safe word beginning `(0, 1, −1)` and containing `−3`,
the letter `−5` occurs before `−3`. -/
theorem trap_neg_three_needs_neg_five (θ : ℕ → ℤ → Bool) (Q : List ℤ) (hS : Safe (treeLt θ) Q)
    (hpre : [0, 1, -1] <+: Q) (h3 : (-3 : ℤ) ∈ Q) :
    (-5 : ℤ) ∈ Q ∧ Q.idxOf (-5) < Q.idxOf (-3) := by
  obtain ⟨rest, rfl⟩ := hpre
  have e2 : (2 * (-1) - 1 : ℤ) = -3 := by norm_num
  have e3 : (3 * (-1) - 2 * 1 : ℤ) = -5 := by norm_num
  have h1 := ((treeLt_safe_iff θ _).1 hS).1 1 (-1) (by simp) (by simp)
    (by rw [e2]; exact h3) ?_ ?_
  · rw [e2, e3] at h1; exact h1
  · simp [List.idxOf_cons]
  · have : (2 * (-1) - 1 : ℤ) = -3 := by norm_num
    rw [this]
    simp [List.idxOf_cons]

end Erdos195
namespace E195Tree
open Erdos195

lemma val_eq_of {d : ℤ} {k : ℕ} (h1 : (2 : ℤ) ^ k ∣ d) (h2 : ¬ (2 : ℤ) ^ (k + 1) ∣ d) :
    padicValInt 2 d = k := by
  have hd : d ≠ 0 := by rintro rfl; exact h2 (dvd_zero _)
  have a := le_val_of_dvd hd h1
  by_contra hne
  exact h2 (dvd_of_le_val (by omega))

lemma not_dvd_succ_val {y : ℤ} (hy : y ≠ 0) : ¬ (2 : ℤ) ^ (padicValInt 2 y + 1) ∣ y := by
  intro h; have := le_val_of_dvd hy h; omega

end E195Tree

namespace E195Tree
open Erdos195

lemma pvk (k : ℕ) {d : ℤ} (h1 : (2 : ℤ) ^ k ∣ d) (h2 : ¬ (2 : ℤ) ^ (k + 1) ∣ d) :
    padicValInt 2 d = k := val_eq_of h1 h2
lemma pv0 {d : ℤ} (h2 : ¬ (2 : ℤ) ^ (0 + 1) ∣ d) : padicValInt 2 d = 0 := pvk 0 (by simp) h2
lemma pv1 {d : ℤ} (h1 : (2 : ℤ) ^ 1 ∣ d) (h2 : ¬ (2 : ℤ) ^ (1 + 1) ∣ d) :
    padicValInt 2 d = 1 := pvk 1 h1 h2
lemma pv2 {d : ℤ} (h1 : (2 : ℤ) ^ 2 ∣ d) (h2 : ¬ (2 : ℤ) ^ (2 + 1) ∣ d) :
    padicValInt 2 d = 2 := pvk 2 h1 h2
lemma pv3 {d : ℤ} (h1 : (2 : ℤ) ^ 3 ∣ d) (h2 : ¬ (2 : ℤ) ^ (3 + 1) ∣ d) :
    padicValInt 2 d = 3 := pvk 3 h1 h2
lemma pv4 {d : ℤ} (h1 : (2 : ℤ) ^ 4 ∣ d) (h2 : ¬ (2 : ℤ) ^ (4 + 1) ∣ d) :
    padicValInt 2 d = 4 := pvk 4 h1 h2

lemma val_odd0 {d : ℤ} (hd : d % 2 = 1) : padicValInt 2 d = 0 :=
  pvk 0 (by simp) (by rw [zero_add, pow_one]; omega)

lemma val_mod4_two {d : ℤ} (hd : d % 4 = 2) : padicValInt 2 d = 1 :=
  pvk 1 (by rw [pow_one]; omega) (by norm_num; omega)

lemma prefix_idx {L Q : List ℤ} (h : L <+: Q) {x : ℤ} (hx : x ∈ L) :
    Q.idxOf x = L.idxOf x := by
  obtain ⟨s, rfl⟩ := h; exact List.idxOf_append_of_mem hx

lemma prefix_idx_ge {L Q : List ℤ} (h : L <+: Q) {x : ℤ} (hx : x ∉ L) :
    L.length ≤ Q.idxOf x := by
  obtain ⟨s, rfl⟩ := h; rw [List.idxOf_append_of_notMem hx]; omega

lemma prefix_mem {L Q : List ℤ} (h : L <+: Q) {x : ℤ} (hx : x ∈ L) : x ∈ Q :=
  h.subset hx

/-- forced value of an open in-order pair -/
lemma open_forced {θ : ℕ → ℤ → Bool} {Q : List ℤ} (hS : Safe (treeLt θ) Q) {a b : ℤ}
    (ha : a ∈ Q) (hb : b ∈ Q) (i : Q.idxOf a < Q.idxOf b) (n2 : 2 * b - a ∉ Q)
    (n3 : 3 * b - 2 * a ∉ Q) :
    (θ (padicValInt 2 (b - a)) (a % 2 ^ padicValInt 2 (b - a)) = true ↔
      bitOne b (padicValInt 2 (b - a))) :=
  ((treeLt_safe_iff θ Q).1 hS).2 a b ha hb i n2 n3

/-- in-order 3-AP whose first two terms lie in a prefix: fourth term present, before the third -/
lemma prefix_ap {θ : ℕ → ℤ → Bool} {L Q : List ℤ} (hS : Safe (treeLt θ) Q) (h : L <+: Q)
    {a b : ℤ} (ha : a ∈ L) (hb : b ∈ L) (i : L.idxOf a < L.idxOf b) (hc : 2 * b - a ∈ Q)
    (hcL : 2 * b - a ∉ L) :
    3 * b - 2 * a ∈ Q ∧ Q.idxOf (3 * b - 2 * a) < Q.idxOf (2 * b - a) := by
  have i1 : Q.idxOf a < Q.idxOf b := by rw [prefix_idx h ha, prefix_idx h hb]; exact i
  have i2 : Q.idxOf b < Q.idxOf (2 * b - a) := by
    rw [prefix_idx h hb]
    exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem hb) (prefix_idx_ge h hcL)
  exact ((treeLt_safe_iff θ Q).1 hS).1 a b (prefix_mem h ha) (prefix_mem h hb) hc i1 i2

end E195Tree

namespace Erdos195
open E195Tree

/-- **Root conflict.** In a tree-safe word, two in-order pairs `(a,b)`, `(a',b')` with odd
differences, `b` odd and `b'` even, force opposite values at the root node `(0,0)`; hence one of
them is closed: `Q` meets `{2b-a, 3b-2a, 2b'-a', 3b'-2a'}`. -/
theorem tree_root_conflict (θ : ℕ → ℤ → Bool) (Q : List ℤ) (hS : Safe (treeLt θ) Q)
    (a b a' b' : ℤ) (ha : a ∈ Q) (hb : b ∈ Q) (ha' : a' ∈ Q) (hb' : b' ∈ Q)
    (i : Q.idxOf a < Q.idxOf b) (i' : Q.idxOf a' < Q.idxOf b')
    (hd : (b - a) % 2 = 1) (hd' : (b' - a') % 2 = 1) (hbo : b % 2 = 1) (hbe : b' % 2 = 0) :
    2 * b - a ∈ Q ∨ 3 * b - 2 * a ∈ Q ∨ 2 * b' - a' ∈ Q ∨ 3 * b' - 2 * a' ∈ Q := by
  by_contra hc
  push Not at hc
  obtain ⟨n2, n3, n2', n3'⟩ := hc
  have c := open_forced hS ha hb i n2 n3
  have c' := open_forced hS ha' hb' i' n2' n3'
  rw [val_odd0 hd] at c
  rw [val_odd0 hd'] at c'
  simp only [pow_zero, Int.emod_one] at c c'
  unfold bitOne at c c'
  simp only [pow_zero, Int.ediv_one] at c c'
  rw [hbo] at c; rw [hbe] at c'
  simp at c c'
  rw [c] at c'; simp at c'

end Erdos195

namespace Erdos195
open E195Tree

/-- **P\* = (0,1,-1,-5) and (0,1,-1,-5,3) are tree-safe (Astra tree5 Prop 4, tree6 Prop 1b)**, both
with the ε-type witness θ(k,·) = [k ≤ 1]. -/
theorem pstar_tree_safe :
    Safe (treeLt fun k _ => decide (k ≤ 1)) [0, 1, -1, -5] ∧
    Safe (treeLt fun k _ => decide (k ≤ 1)) [0, 1, -1, -5, 3] := by
  constructor
  · rw [treeLt_safe_iff]
    constructor
    · intro a b ha hb hc i1 i2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first | (exfalso; revert i1; decide) | (exfalso; revert hc; decide) |
          (exfalso; revert i2; decide)
    · intro a b ha hb i n2 n3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first | (exfalso; revert i; decide) | (exfalso; revert n2; decide) |
          (exfalso; revert n3; decide) |
          (simp (disch := decide) only [pv0, pv1, pv2, pv3, pv4]; unfold bitOne; decide)
  · rw [treeLt_safe_iff]
    constructor
    · intro a b ha hb hc i1 i2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
        first | (exfalso; revert i1; decide) | (exfalso; revert hc; decide) |
          (exfalso; revert i2; decide)
    · intro a b ha hb i n2 n3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
        first | (exfalso; revert i; decide) | (exfalso; revert n2; decide) |
          (exfalso; revert n3; decide) |
          (simp (disch := decide) only [pv0, pv1, pv2, pv3, pv4]; unfold bitOne; decide)

end Erdos195


namespace Erdos195
open E195Tree

/-- **Forced fourth terms (Astra tree5 Prop 3, tree6 Prop 1a).** In every tree-safe word beginning
`0, 1, -1` that contains `-3`, the letter `-5` occurs before `-3`; in every tree-safe word beginning
`0, 1, -1, -5` that contains `2`, the letter `3` occurs before `2`. -/
theorem pstar_forced_fourth (θ : ℕ → ℤ → Bool) (Q : List ℤ) (hS : Safe (treeLt θ) Q) :
    ([0, 1, -1] <+: Q → -3 ∈ Q → -5 ∈ Q ∧ Q.idxOf (-5) < Q.idxOf (-3)) ∧
    ([0, 1, -1, -5] <+: Q → 2 ∈ Q → 3 ∈ Q ∧ Q.idxOf 3 < Q.idxOf 2) := by
  constructor
  · intro hpre h3
    have := prefix_ap (a := 1) (b := -1) hS hpre (by simp) (by simp) (by decide)
      (by norm_num; exact h3) (by decide)
    norm_num at this; exact this
  · intro hpre h2
    have := prefix_ap (a := 0) (b := 1) hS hpre (by simp) (by simp) (by decide)
      (by norm_num; exact h2) (by decide)
    norm_num at this; exact this

/-- **Astra tree6 Thm 2 (with its corollary).** Let `Q` be a tree-safe word beginning
`P* = (0, 1, -1, -5)` and containing `2`. Then `3` occurs before `2`, and either `Q` meets both
`{5, 8}` and `{9, 16}`, or `Q` meets both `{-2, -3}` and `{-10, -15}`. Consequently `Q` has at
least three letters outside `{-5, -1, 0, 1, 2}`. -/
theorem pstar_two_three_aux (θ : ℕ → ℤ → Bool) (Q : List ℤ) (hS : Safe (treeLt θ) Q)
    (hpre : [0, 1, -1, -5] <+: Q) (h2 : (2 : ℤ) ∈ Q) :
    (3 ∈ Q ∧ Q.idxOf 3 < Q.idxOf 2) ∧
    (((5 ∈ Q ∨ 8 ∈ Q) ∧ (9 ∈ Q ∨ 16 ∈ Q)) ∨ ((-2 ∈ Q ∨ -3 ∈ Q) ∧ (-10 ∈ Q ∨ -15 ∈ Q))) ∧
    ∃ x ∈ Q, ∃ y ∈ Q, ∃ z ∈ Q, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x ∉ [-5, -1, 0, 1, 2] ∧ y ∉ [-5, -1, 0, 1, 2] ∧ z ∉ [-5, -1, 0, 1, 2] := by
  have h3 := (pstar_forced_fourth θ Q hS).2 hpre h2
  have m0 : (0 : ℤ) ∈ Q := prefix_mem hpre (by simp)
  have mm1 : (-1 : ℤ) ∈ Q := prefix_mem hpre (by simp)
  have mm5 : (-5 : ℤ) ∈ Q := prefix_mem hpre (by simp)
  have ge2 := prefix_idx_ge hpre (x := 2) (by decide)
  have i01 : Q.idxOf 0 < Q.idxOf (-1) := by
    rw [prefix_idx hpre (by simp), prefix_idx hpre (by simp)]; decide
  have i05 : Q.idxOf 0 < Q.idxOf (-5) := by
    rw [prefix_idx hpre (by simp), prefix_idx hpre (by simp)]; decide
  have i12 : Q.idxOf (-1) < Q.idxOf 2 := by
    rw [prefix_idx hpre (by simp)]; simp at ge2 ⊢; omega
  have i52 : Q.idxOf (-5) < Q.idxOf 2 := by
    rw [prefix_idx hpre (by simp)]; simp at ge2 ⊢; omega
  have c1 : (-2 : ℤ) ∈ Q ∨ (-3 : ℤ) ∈ Q ∨ (5 : ℤ) ∈ Q ∨ (8 : ℤ) ∈ Q := by
    have := tree_root_conflict θ Q hS 0 (-1) (-1) 2 m0 mm1 mm1 h2 i01 i12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have c2 : (-2 : ℤ) ∈ Q ∨ (-3 : ℤ) ∈ Q ∨ (9 : ℤ) ∈ Q ∨ (16 : ℤ) ∈ Q := by
    have := tree_root_conflict θ Q hS 0 (-1) (-5) 2 m0 mm1 mm5 h2 i01 i52
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have c3 : (-10 : ℤ) ∈ Q ∨ (-15 : ℤ) ∈ Q ∨ (5 : ℤ) ∈ Q ∨ (8 : ℤ) ∈ Q := by
    have := tree_root_conflict θ Q hS 0 (-5) (-1) 2 m0 mm5 mm1 h2 i05 i12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have c4 : (-10 : ℤ) ∈ Q ∨ (-15 : ℤ) ∈ Q ∨ (9 : ℤ) ∈ Q ∨ (16 : ℤ) ∈ Q := by
    have := tree_root_conflict θ Q hS 0 (-5) (-5) 2 m0 mm5 mm5 h2 i05 i52
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have key : ((5 ∈ Q ∨ 8 ∈ Q) ∧ (9 ∈ Q ∨ 16 ∈ Q)) ∨
      ((-2 ∈ Q ∨ -3 ∈ Q) ∧ (-10 ∈ Q ∨ -15 ∈ Q)) := by
    by_cases hA : (-2 : ℤ) ∈ Q ∨ (-3 : ℤ) ∈ Q
    · by_cases hB : (-10 : ℤ) ∈ Q ∨ (-15 : ℤ) ∈ Q
      · exact Or.inr ⟨hA, hB⟩
      · left
        push Not at hB
        refine ⟨?_, ?_⟩
        · rcases c3 with h | h | h | h
          · exact absurd h hB.1
          · exact absurd h hB.2
          · exact Or.inl h
          · exact Or.inr h
        · rcases c4 with h | h | h | h
          · exact absurd h hB.1
          · exact absurd h hB.2
          · exact Or.inl h
          · exact Or.inr h
    · left
      push Not at hA
      refine ⟨?_, ?_⟩
      · rcases c1 with h | h | h | h
        · exact absurd h hA.1
        · exact absurd h hA.2
        · exact Or.inl h
        · exact Or.inr h
      · rcases c2 with h | h | h | h
        · exact absurd h hA.1
        · exact absurd h hA.2
        · exact Or.inl h
        · exact Or.inr h
  refine ⟨h3, key, ?_⟩
  have pick : ∀ p q : ℤ, (p ∈ Q ∨ q ∈ Q) → ∃ x ∈ Q, x = p ∨ x = q := by
    rintro p q (h | h)
    · exact ⟨p, h, Or.inl rfl⟩
    · exact ⟨q, h, Or.inr rfl⟩
  rcases key with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · obtain ⟨x, hx, ex⟩ := pick _ _ hA
    obtain ⟨y, hy, ey⟩ := pick _ _ hB
    refine ⟨3, h3.1, x, hx, y, hy, ?_⟩
    rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;> decide
  · obtain ⟨x, hx, ex⟩ := pick _ _ hA
    obtain ⟨y, hy, ey⟩ := pick _ _ hB
    refine ⟨3, h3.1, x, hx, y, hy, ?_⟩
    rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;> decide

end Erdos195


namespace Erdos195
open E195Tree

/-- **Same-node conflict.** Two in-order pairs of a tree-safe word at the same node
(`ν₂(b-a) = ν₂(b'-a') = k`, `a ≡ a' mod 2^k`) whose second entries have different `k`-th digits
cannot both be open. -/
theorem tree_node_conflict (θ : ℕ → ℤ → Bool) (Q : List ℤ) (hS : Safe (treeLt θ) Q)
    (a b a' b' : ℤ) (k : ℕ) (ha : a ∈ Q) (hb : b ∈ Q) (ha' : a' ∈ Q) (hb' : b' ∈ Q)
    (i : Q.idxOf a < Q.idxOf b) (i' : Q.idxOf a' < Q.idxOf b')
    (hk : padicValInt 2 (b - a) = k) (hk' : padicValInt 2 (b' - a') = k)
    (hr : a % 2 ^ k = a' % 2 ^ k) (hbits : ¬ (bitOne b k ↔ bitOne b' k)) :
    2 * b - a ∈ Q ∨ 3 * b - 2 * a ∈ Q ∨ 2 * b' - a' ∈ Q ∨ 3 * b' - 2 * a' ∈ Q := by
  by_contra hc
  push Not at hc
  obtain ⟨n2, n3, n2', n3'⟩ := hc
  have c := open_forced hS ha hb i n2 n3
  have c' := open_forced hS ha' hb' i' n2' n3'
  rw [hk, hr] at c
  rw [hk'] at c'
  exact hbits (c.symm.trans c')

/-- **Astra tree7 Props 1–2 and Thm 3.** Let `Q` be a tree-safe word beginning
`P* = (0, 1, -1, -5)` and containing `2`.
* (Branch A) If both root pairs `(0,-1)`, `(0,-5)` are closed in `Q`, then `-3, -15 ∈ Q` and `Q`
  meets `{-11, -17, -29, -43}`.
* (Branch B) Otherwise `Q` meets `{5, 8}` and `{9, 16}`; `8 ∈ Q` forces `Q` to meet `{17, 26}`,
  and `5 ∈ Q` forces `Q` to meet `{-11, -17, 15, 25}`.
* In all cases `Q` has at least four distinct letters outside `{-5, -1, 0, 1, 2}`. -/
theorem pstar_two_four_aux (θ : ℕ → ℤ → Bool) (Q : List ℤ) (hS : Safe (treeLt θ) Q)
    (hpre : [0, 1, -1, -5] <+: Q) (h2 : (2 : ℤ) ∈ Q) :
    (((-2 ∈ Q ∨ -3 ∈ Q) ∧ (-10 ∈ Q ∨ -15 ∈ Q)) →
      -3 ∈ Q ∧ -15 ∈ Q ∧ (-11 ∈ Q ∨ -17 ∈ Q ∨ -29 ∈ Q ∨ -43 ∈ Q)) ∧
    (¬ ((-2 ∈ Q ∨ -3 ∈ Q) ∧ (-10 ∈ Q ∨ -15 ∈ Q)) →
      ((5 ∈ Q ∨ 8 ∈ Q) ∧ (9 ∈ Q ∨ 16 ∈ Q)) ∧ (8 ∈ Q → 17 ∈ Q ∨ 26 ∈ Q) ∧
      (5 ∈ Q → -11 ∈ Q ∨ -17 ∈ Q ∨ 15 ∈ Q ∨ 25 ∈ Q)) ∧
    ∃ x ∈ Q, ∃ y ∈ Q, ∃ z ∈ Q, ∃ w ∈ Q, [x, y, z, w].Nodup ∧
      ∀ e ∈ [x, y, z, w], e ∉ [-5, -1, 0, 1, 2] := by
  obtain ⟨h3, key, -⟩ := pstar_two_three_aux θ Q hS hpre h2
  have m0 : (0 : ℤ) ∈ Q := prefix_mem hpre (by simp)
  have m1 : (1 : ℤ) ∈ Q := prefix_mem hpre (by simp)
  have mm1 : (-1 : ℤ) ∈ Q := prefix_mem hpre (by simp)
  have mm5 : (-5 : ℤ) ∈ Q := prefix_mem hpre (by simp)
  have late : ∀ x : ℤ, x ∈ Q → x ∉ [0, 1, -1, -5] → ∀ y ∈ [0, 1, -1, -5],
      Q.idxOf y < Q.idxOf x := by
    intro x hx hxL y hy
    have g := prefix_idx_ge hpre hxL
    rw [prefix_idx hpre hy]
    have := List.idxOf_lt_length_of_mem hy
    simp only [List.length_cons, List.length_nil] at g this ⊢
    omega
  have i15 : Q.idxOf 1 < Q.idxOf (-5) := by
    rw [prefix_idx hpre (by simp), prefix_idx hpre (by simp)]; decide
  -- Branch A
  have brA : ((-2 ∈ Q ∨ -3 ∈ Q) ∧ (-10 ∈ Q ∨ -15 ∈ Q)) →
      -3 ∈ Q ∧ -15 ∈ Q ∧ (-11 ∈ Q ∨ -17 ∈ Q ∨ -29 ∈ Q ∨ -43 ∈ Q) := by
    rintro ⟨hA, hB⟩
    have m3 : (-3 : ℤ) ∈ Q := by
      rcases hA with h | h
      · have := prefix_ap (a := 0) (b := -1) hS hpre (by simp) (by simp) (by decide)
          (by norm_num; exact h) (by decide)
        norm_num at this; exact this.1
      · exact h
    have m15 : (-15 : ℤ) ∈ Q := by
      rcases hB with h | h
      · have := prefix_ap (a := 0) (b := -5) hS hpre (by simp) (by simp) (by decide)
          (by norm_num; exact h) (by decide)
        norm_num at this; exact this.1
      · exact h
    refine ⟨m3, m15, ?_⟩
    have c := tree_node_conflict θ Q hS 1 (-5) (-1) (-15) 1 m1 mm5 mm1 m15 i15
      (late _ m15 (by decide) _ (by simp))
      (pv1 (by decide) (by decide)) (pv1 (by decide) (by decide)) (by decide)
      (by unfold bitOne; decide)
    norm_num at c
    exact c
  -- Branch B
  have brB : ¬ ((-2 ∈ Q ∨ -3 ∈ Q) ∧ (-10 ∈ Q ∨ -15 ∈ Q)) →
      ((5 ∈ Q ∨ 8 ∈ Q) ∧ (9 ∈ Q ∨ 16 ∈ Q)) ∧ (8 ∈ Q → 17 ∈ Q ∨ 26 ∈ Q) ∧
      (5 ∈ Q → -11 ∈ Q ∨ -17 ∈ Q ∨ 15 ∈ Q ∨ 25 ∈ Q) := by
    intro hn
    have hk : (5 ∈ Q ∨ 8 ∈ Q) ∧ (9 ∈ Q ∨ 16 ∈ Q) := by
      rcases key with h | h
      · exact h
      · exact absurd h hn
    refine ⟨hk, fun h8 => ?_, fun h5 => ?_⟩
    · have i8 := late _ h8 (by decide) (-1) (by simp)
      by_cases hA : (-2 : ℤ) ∈ Q ∨ (-3 : ℤ) ∈ Q
      · have hB : ¬ ((-10 : ℤ) ∈ Q ∨ (-15 : ℤ) ∈ Q) := fun hB => hn ⟨hA, hB⟩
        have c := tree_root_conflict θ Q hS 0 (-5) (-1) 8 m0 mm5 mm1 h8
          (by rw [prefix_idx hpre (by simp), prefix_idx hpre (by simp)]; decide) i8
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        norm_num at c
        push Not at hB
        rcases c with h | h | h | h
        · exact absurd h hB.1
        · exact absurd h hB.2
        · exact Or.inl h
        · exact Or.inr h
      · have c := tree_root_conflict θ Q hS 0 (-1) (-1) 8 m0 mm1 mm1 h8
          (by rw [prefix_idx hpre (by simp), prefix_idx hpre (by simp)]; decide) i8
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        norm_num at c
        push Not at hA
        rcases c with h | h | h | h
        · exact absurd h hA.1
        · exact absurd h hA.2
        · exact Or.inl h
        · exact Or.inr h
    · have c := tree_node_conflict θ Q hS 1 (-5) (-5) 5 1 m1 mm5 mm5 h5 i15
        (late _ h5 (by decide) _ (by simp))
        (pv1 (by decide) (by decide)) (pv1 (by decide) (by decide)) (by decide)
        (by unfold bitOne; decide)
      norm_num at c
      exact c
  refine ⟨brA, brB, ?_⟩
  have pick : ∀ p q : ℤ, (p ∈ Q ∨ q ∈ Q) → ∃ x ∈ Q, x = p ∨ x = q := by
    rintro p q (h | h)
    · exact ⟨p, h, Or.inl rfl⟩
    · exact ⟨q, h, Or.inr rfl⟩
  by_cases hAB : (-2 ∈ Q ∨ -3 ∈ Q) ∧ (-10 ∈ Q ∨ -15 ∈ Q)
  · obtain ⟨m3, m15, c⟩ := brA hAB
    have pick4 : ∃ x ∈ Q, x = -11 ∨ x = -17 ∨ x = -29 ∨ x = -43 := by
      rcases c with h | h | h | h
      · exact ⟨_, h, Or.inl rfl⟩
      · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
      · exact ⟨_, h, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨_, h, Or.inr (Or.inr (Or.inr rfl))⟩
    obtain ⟨x, hx, ex⟩ := pick4
    refine ⟨3, h3.1, -3, m3, -15, m15, x, hx, ?_⟩
    rcases ex with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨⟨h58, h916⟩, h8, h5⟩ := brB hAB
    obtain ⟨y, hy, ey⟩ := pick _ _ h916
    by_cases m8 : (8 : ℤ) ∈ Q
    · obtain ⟨z, hz, ez⟩ := pick _ _ (h8 m8)
      refine ⟨3, h3.1, 8, m8, y, hy, z, hz, ?_⟩
      rcases ey with rfl | rfl <;> rcases ez with rfl | rfl <;> decide
    · have m5 : (5 : ℤ) ∈ Q := by
        rcases h58 with h | h
        · exact h
        · exact absurd h m8
      have pick4 : ∃ x ∈ Q, x = -11 ∨ x = -17 ∨ x = 15 ∨ x = 25 := by
        rcases h5 m5 with h | h | h | h
        · exact ⟨_, h, Or.inl rfl⟩
        · exact ⟨_, h, Or.inr (Or.inl rfl)⟩
        · exact ⟨_, h, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨_, h, Or.inr (Or.inr (Or.inr rfl))⟩
      obtain ⟨z, hz, ez⟩ := pick4
      refine ⟨3, h3.1, 5, m5, y, hy, z, hz, ?_⟩
      rcases ey with rfl | rfl <;> rcases ez with rfl | rfl | rfl | rfl <;> decide

end Erdos195

namespace E195Tree
open Erdos195

lemma pow3_gap {a b : ℕ} (h : (3 : ℤ) ^ a < 3 ^ b) : 3 * 3 ^ a ≤ (3 : ℤ) ^ b := by
  have hab : a < b := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 3)).1 h
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) hab

lemma pow3_no_between {a b : ℕ} (h1 : (3 : ℤ) ^ a < 3 ^ b) (h2 : (3 : ℤ) ^ b < 3 * 3 ^ a) : False := by
  have := pow3_gap h1; omega

lemma pow3_pos' (a : ℕ) : (0 : ℤ) < 3 ^ a := by positivity

lemma pow3_ge9 (j : ℕ) : (9 : ℤ) ≤ 3 ^ (j + 2) := by
  rw [pow_add]; have := pow3_pos' j
  have h1 : (1 : ℤ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

end E195Tree

namespace Erdos195
open E195Tree

/-- **Infinite max-rule cascade (Astra tree5 Thm 2).** For every `m`, let
`R_m = (0, 1, -1, 5, 3, 2, w_1, …, w_m)` with `w_j = 2·3^(j+1) - 1` (so `w_0 = 5`).
Then every in-order 3-AP of `R_m` has its fourth term in `R_m` before its third term;
the pairs `(1,-1)` and `(-1,w_m)` are both open, at the same level 1 and node `(1, 1 mod 2)`,
with opposite bits, so `R_m` is not tree-safe for any tree witness; and the fourth term of
`(-1, w_m)` is `w_{m+1}`, larger than every letter of `R_m` (so the rule "close the conflict at the
maximum by its fourth term" passes from `R_m` to `R_{m+1}` and never terminates). -/
theorem max_rule_cascade (m : ℕ) (R : List ℤ)
    (hR : R = [0, 1, -1, 5, 3, 2] ++ (List.range m).map (fun j : ℕ => (2 : ℤ) * 3 ^ (j + 2) - 1))
    (w : ℤ) (hw : w = 2 * 3 ^ (m + 1) - 1) :
    (∀ a b : ℤ, a ∈ R → b ∈ R → 2 * b - a ∈ R → R.idxOf a < R.idxOf b →
        R.idxOf b < R.idxOf (2 * b - a) →
        3 * b - 2 * a ∈ R ∧ R.idxOf (3 * b - 2 * a) < R.idxOf (2 * b - a)) ∧
    w ∈ R ∧ R.idxOf 1 < R.idxOf (-1) ∧ R.idxOf (-1) < R.idxOf w ∧
    2 * (-1) - 1 ∉ R ∧ 3 * (-1) - 2 * 1 ∉ R ∧ 2 * w - (-1) ∉ R ∧ 3 * w - 2 * (-1) ∉ R ∧
    padicValInt 2 (-1 - 1) = 1 ∧ padicValInt 2 (w - (-1)) = 1 ∧
    (1 : ℤ) % 2 ^ 1 = (-1) % 2 ^ 1 ∧ ¬ (bitOne (-1) 1 ↔ bitOne w 1) ∧
    (¬ ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) R) ∧
    3 * w - 2 * (-1) = 2 * 3 ^ (m + 2) - 1 ∧ ∀ x ∈ R, x < 3 * w - 2 * (-1) := by
  set L : List ℤ := [0, 1, -1, 5, 3, 2] with hL
  have hpre : L <+: R := by rw [hR]; exact List.prefix_append _ _
  have memR : ∀ x, x ∈ R ↔ x ∈ L ∨ ∃ j, j < m ∧ x = 2 * 3 ^ (j + 2) - 1 := by
    intro x; rw [hR]; simp only [List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, rfl⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, rfl⟩
  have hLmem : ∀ x, x ∈ L → -1 ≤ x ∧ x ≤ 5 := by
    intro x hx; simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have h3m : (3 : ℤ) ≤ 3 ^ (m + 1) := by
    have : (1 : ℤ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  have bound : ∀ x ∈ R, -1 ≤ x ∧ x ≤ w := by
    intro x hx
    rcases (memR x).1 hx with h | ⟨j, hj, rfl⟩
    · have := hLmem x h; constructor <;> [exact this.1; (rw [hw]; linarith [this.2])]
    · have := pow3_ge9 j
      have : (3 : ℤ) ^ (j + 2) ≤ 3 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      constructor <;> [linarith; (rw [hw]; linarith)]
  have idxge : ∀ x, x ∉ L → L.length ≤ R.idxOf x := fun x hx => prefix_idx_ge hpre hx
  -- the AP condition
  have apc : ∀ a b : ℤ, a ∈ R → b ∈ R → 2 * b - a ∈ R → R.idxOf a < R.idxOf b →
      R.idxOf b < R.idxOf (2 * b - a) →
      3 * b - 2 * a ∈ R ∧ R.idxOf (3 * b - 2 * a) < R.idxOf (2 * b - a) := by
    intro a b ha hb hc i1 i2
    have hab : a ≠ b := ne_of_idx i1
    rcases (memR _).1 hc with hcL | ⟨j, hj, hcj⟩
    · -- everything happens in the prefix
      have icL : R.idxOf (2 * b - a) < 6 := by
        rw [prefix_idx hpre hcL]; exact List.idxOf_lt_length_of_mem hcL
      have haL : a ∈ L := by
        by_contra h; have := idxge a h; simp [hL] at this; omega
      have hbL : b ∈ L := by
        by_contra h; have := idxge b h; simp [hL] at this; omega
      rw [prefix_idx hpre haL, prefix_idx hpre hbL, prefix_idx hpre hcL] at *
      have key : ∀ a ∈ L, ∀ b ∈ L, 2 * b - a ∈ L → L.idxOf a < L.idxOf b →
          L.idxOf b < L.idxOf (2 * b - a) →
          3 * b - 2 * a ∈ L ∧ L.idxOf (3 * b - 2 * a) < L.idxOf (2 * b - a) := by
        rw [hL]; decide
      obtain ⟨k1, k2⟩ := key a haL b hbL hcL i1 i2
      exact ⟨prefix_mem hpre k1, by rw [prefix_idx hpre k1]; exact k2⟩
    · exfalso
      have hQ := pow3_ge9 j
      rcases (memR b).1 hb with hbL | ⟨i, hi, rfl⟩
      · have := hLmem b hbL; have := (bound a ha).1; linarith
      · have hP := pow3_ge9 i
        rcases (memR a).1 ha with haL | ⟨k, hk, rfl⟩
        · have := hLmem a haL
          apply pow3_no_between (a := i + 2) (b := j + 2) <;> linarith
        · have hK := pow3_ge9 k
          rcases lt_trichotomy ((3 : ℤ) ^ (k + 2)) (3 ^ (i + 2)) with h | h | h
          · have := pow3_gap h
            apply pow3_no_between (a := i + 2) (b := j + 2) <;> linarith
          · exact hab (by rw [h])
          · have := pow3_gap h; linarith
  have wR : w ∈ R := by
    rcases m with _ | n
    · rw [hw]; norm_num; exact prefix_mem hpre (by simp [hL])
    · exact (memR w).2 (Or.inr ⟨n, by omega, by rw [hw]⟩)
  have i1 : R.idxOf 1 < R.idxOf (-1) := by
    rw [prefix_idx hpre (by simp [hL]), prefix_idx hpre (by simp [hL])]; simp [hL]
  have i2 : R.idxOf (-1) < R.idxOf w := by
    rw [prefix_idx hpre (by simp [hL])]
    rcases m with _ | n
    · rw [hw, prefix_idx hpre (by simp [hL])]; norm_num [hL]
    · have : w ∉ L := by
        intro h; have := hLmem w h; rw [hw] at this
        have : (9 : ℤ) ≤ 3 ^ (n + 1 + 1) := pow3_ge9 n
        linarith
      have := idxge w this; simp [hL] at this ⊢; omega
  have n1 : 2 * (-1) - 1 ∉ R := fun h => by have := (bound _ h).1; norm_num at this
  have n2 : 3 * (-1) - 2 * 1 ∉ R := fun h => by have := (bound _ h).1; norm_num at this
  have wpos : (5 : ℤ) ≤ w := by rw [hw]; linarith
  have n3 : 2 * w - (-1) ∉ R := fun h => by have := (bound _ h).2; linarith
  have n4 : 3 * w - 2 * (-1) ∉ R := fun h => by have := (bound _ h).2; linarith
  have v1 : padicValInt 2 (-1 - 1) = 1 := pv1 (by norm_num) (by norm_num)
  have todd : (3 : ℤ) ^ (m + 1) % 2 = 1 := by
    have : Odd ((3 : ℤ) ^ (m + 1)) := Odd.pow (by decide)
    exact Int.odd_iff.1 this
  have v2 : padicValInt 2 (w - (-1)) = 1 := by
    apply pv1
    · rw [hw]; norm_num
    · rw [hw]; norm_num
      intro h; obtain ⟨c, hc⟩ := h; omega
  have r1 : (1 : ℤ) % 2 ^ 1 = (-1) % 2 ^ 1 := by norm_num
  have bits : ¬ (bitOne (-1) 1 ↔ bitOne w 1) := by
    unfold bitOne; rw [hw]; norm_num; omega
  refine ⟨apc, wR, i1, i2, n1, n2, n3, n4, v1, v2, r1, bits, ?_, ?_, ?_⟩
  · rintro ⟨θ, hS⟩
    have mm1 : (1 : ℤ) ∈ R := prefix_mem hpre (by simp [hL])
    have mm2 : (-1 : ℤ) ∈ R := prefix_mem hpre (by simp [hL])
    rcases tree_node_conflict θ R hS 1 (-1) (-1) w 1 mm1 mm2 mm2 wR i1 i2 v1 v2 r1 bits with
      h | h | h | h
    · exact n1 h
    · exact n2 h
    · exact n3 h
    · exact n4 h
  · rw [hw]; ring
  · intro x hx; have := (bound x hx).2; linarith

/-- **Astra tree9 Prop 5.** `(0, 1, 3)` is tree-safe (e.g. for the constant witness `true`),
but `(0, 1, 3, 9)` is not tree-safe for any tree witness: the open pairs `(1,3)` and `(3,9)` sit at
the same node `(1, 1 mod 2)` with opposite bits. So numerical extremality of the new letter does
not by itself guarantee safety. -/
theorem zero_one_three_nine :
    Safe (treeLt fun _ _ => true) [0, 1, 3] ∧
    ¬ ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) [0, 1, 3, 9] := by
  constructor
  · rw [treeLt_safe_iff]
    constructor
    · intro a b ha hb hc i1 i2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | (exfalso; revert i1; decide) | (exfalso; revert hc; decide) |
          (exfalso; revert i2; decide)
    · intro a b ha hb i n2 n3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | (exfalso; revert i; decide) | (exfalso; revert n2; decide) |
          (exfalso; revert n3; decide) |
          (simp (disch := decide) only [pv0, pv1, pv2, pv3, pv4]; unfold bitOne; decide)
  · rintro ⟨θ, hS⟩
    rcases tree_node_conflict θ [0, 1, 3, 9] hS 1 3 3 9 1 (by simp) (by simp) (by simp) (by simp)
      (by decide) (by decide) (pv1 (by norm_num) (by norm_num)) (pv1 (by norm_num) (by norm_num))
      (by norm_num) (by unfold bitOne; norm_num) with h | h | h | h <;> revert h <;> decide

end Erdos195


open Erdos195 in
theorem solution (m : ℕ) (R : List ℤ)
    (hR : R = [0, 1, -1, 5, 3, 2] ++ (List.range m).map (fun j : ℕ => (2 : ℤ) * 3 ^ (j + 2) - 1))
    (w : ℤ) (hw : w = 2 * 3 ^ (m + 1) - 1) :
    (∀ a b : ℤ, a ∈ R → b ∈ R → 2 * b - a ∈ R → R.idxOf a < R.idxOf b →
        R.idxOf b < R.idxOf (2 * b - a) →
        3 * b - 2 * a ∈ R ∧ R.idxOf (3 * b - 2 * a) < R.idxOf (2 * b - a)) ∧
    w ∈ R ∧ R.idxOf 1 < R.idxOf (-1) ∧ R.idxOf (-1) < R.idxOf w ∧
    2 * (-1) - 1 ∉ R ∧ 3 * (-1) - 2 * 1 ∉ R ∧ 2 * w - (-1) ∉ R ∧ 3 * w - 2 * (-1) ∉ R ∧
    padicValInt 2 (-1 - 1) = 1 ∧ padicValInt 2 (w - (-1)) = 1 ∧
    (1 : ℤ) % 2 ^ 1 = (-1) % 2 ^ 1 ∧ ¬ (bitOne (-1) 1 ↔ bitOne w 1) ∧
    (¬ ∃ θ : ℕ → ℤ → Bool, Safe (treeLt θ) R) ∧
    3 * w - 2 * (-1) = 2 * 3 ^ (m + 2) - 1 ∧ ∀ x ∈ R, x < 3 * w - 2 * (-1) := by
  first
  | exact Erdos195.max_rule_cascade
  | (apply Erdos195.max_rule_cascade <;> assumption)

