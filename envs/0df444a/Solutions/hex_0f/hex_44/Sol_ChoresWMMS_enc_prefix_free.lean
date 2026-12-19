-- Prove2me | solution 1 for ChoresWMMS.enc_prefix_free
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:26:11.524082+00:00
-- url     : https://prove2.me/submissions/03873cf2-534f-4e7f-a39c-686ce664c0b0

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

open ChoresWMMS ChoresWMMS.RatInstance

namespace ENC

theorem core (l l' : List Bool) (s t : List Bool)
    (h : (l.flatMap (fun b => [true, b]) ++ [false]) ++ s =
      (l'.flatMap (fun b => [true, b]) ++ [false]) ++ t) : l = l' ∧ s = t := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simpa using h
    | cons y r' => simp at h
  | cons x r ih =>
    cases l' with
    | nil => simp at h
    | cons y r' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hxy, hr⟩ := h
      have := ih r' (by simpa [List.append_assoc] using hr)
      exact ⟨by rw [hxy, this.1], this.2⟩

theorem bits_inj {a b : ℕ} (h : Nat.bits a = Nat.bits b) : a = b := by
  have hd : Nat.digits 2 a = Nat.digits 2 b := by
    rw [Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h]
  rw [← Nat.ofDigits_digits 2 a, ← Nat.ofDigits_digits 2 b, hd]

theorem encNat_inj (a b : ℕ) (s t : List Bool) (h : encNat a ++ s = encNat b ++ t) :
    a = b ∧ s = t := by
  unfold encNat at h
  obtain ⟨h1, h2⟩ := core _ _ s t h
  exact ⟨bits_inj h1, h2⟩

end ENC

open ENC

theorem solution :
    (∀ (a b : ℕ) (s t : List Bool), encNat a ++ s = encNat b ++ t → a = b ∧ s = t) ∧
    (∀ (p q : ℚ) (s t : List Bool), encRat p ++ s = encRat q ++ t → p = q ∧ s = t) := by
  refine ⟨encNat_inj, fun p q s t h => ?_⟩
  unfold encRat at h
  simp only [List.cons_append, List.cons.injEq, List.append_assoc] at h
  obtain ⟨hsign, h⟩ := h
  obtain ⟨hn, h⟩ := encNat_inj _ _ _ _ h
  obtain ⟨hd, hst⟩ := encNat_inj _ _ _ _ h
  refine ⟨?_, hst⟩
  have hnum : p.num = q.num := by
    by_cases hp : p.num < 0
    · have hq : q.num < 0 := by
        have := hsign; simp only [decide_eq_decide] at this; exact this.mp hp
      omega
    · have hq : ¬ q.num < 0 := by
        have := hsign; simp only [decide_eq_decide] at this; exact fun h' => hp (this.mpr h')
      omega
  exact Rat.ext hnum hd
