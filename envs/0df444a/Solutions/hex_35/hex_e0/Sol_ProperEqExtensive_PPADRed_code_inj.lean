-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.code_inj
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:58:04.143009+00:00
-- url     : https://prove2.me/submissions/47df18c2-b2ab-4d55-8368-fee1e5c0895b

import Mathlib
import Definitions.hex_0f.hex_81.Def_ProperEqExtensive_PPADRed

namespace ProperEqExtensive.PPADRedCI
open ProperEqExtensive

theorem ci_bits_shape (n : ℕ) : (n = 0 ∧ Nat.bits n = []) ∨
    (∃ k, n = 2 * k + 1 ∧ Nat.bits n = true :: Nat.bits k) ∨
    (∃ k, k ≠ 0 ∧ n = 2 * k ∧ Nat.bits n = false :: Nat.bits k) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · by_cases hk : k = 0
    · subst hk; left; simp
    · right; right; exact ⟨k, hk, rfl, Nat.bit0_bits k hk⟩
  · right; left; exact ⟨k, rfl, Nat.bit1_bits k⟩

theorem ci_bits_inj : ∀ n m : ℕ, Nat.bits n = Nat.bits m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    rcases ci_bits_shape n with ⟨h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, hk, h1, h2⟩ <;>
    rcases ci_bits_shape m with ⟨g1, g2⟩ | ⟨j, g1, g2⟩ | ⟨j, hj, g1, g2⟩ <;>
    rw [h2, g2] at h <;> simp at h
    · omega
    · have := ih k (by omega) j h; omega
    · have := ih k (by omega) j h; omega

theorem ci_pairs_pf : ∀ (l l' : List Bool) (r r' : List Bool),
    l.flatMap (fun b => [true, b]) ++ [false] ++ r = l'.flatMap (fun b => [true, b]) ++ [false] ++ r' →
    l = l' ∧ r = r' := by
  intro l
  induction l with
  | nil => intro l' r r' h; cases l' <;> simp_all
  | cons a l ih =>
    intro l' r r' h
    cases l' with
    | nil => simp at h
    | cons b l' =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hab, h⟩ := h
      have := ih l' r r' (by simpa [List.append_assoc] using h)
      exact ⟨by rw [hab, this.1], this.2⟩

theorem ci_encNat_pf (n m : ℕ) (r r' : List Bool) (h : encNat n ++ r = encNat m ++ r') :
    n = m ∧ r = r' := by
  unfold encNat at h
  have := ci_pairs_pf _ _ r r' h
  exact ⟨ci_bits_inj _ _ this.1, this.2⟩

theorem ci_encInt_pf (n m : ℤ) (r r' : List Bool) (h : encInt n ++ r = encInt m ++ r') :
    n = m ∧ r = r' := by
  unfold encInt at h
  simp only [List.cons_append, List.cons.injEq] at h
  obtain ⟨hs, h⟩ := h
  have := ci_encNat_pf _ _ r r' h
  refine ⟨?_, this.2⟩
  have h1 := this.1
  rcases Int.natAbs_eq_natAbs_iff.mp h1 with h2 | h2
  · exact h2
  · by_cases hn : n < 0 <;> by_cases hm : m < 0 <;> simp [hn, hm] at hs <;> omega

theorem ci_encRat_pf (p q : ℚ) (r r' : List Bool) (h : encRat p ++ r = encRat q ++ r') :
    p = q ∧ r = r' := by
  unfold encRat at h
  simp only [List.append_assoc] at h
  have h1 := ci_encInt_pf _ _ _ _ h
  have h2 := ci_encNat_pf _ _ _ _ h1.2
  exact ⟨Rat.ext h1.1 h2.1, h2.2⟩

theorem ci_encList_pf {α : Type} (e : α → List Bool)
    (he : ∀ a b r r', e a ++ r = e b ++ r' → a = b ∧ r = r') :
    ∀ (l l' : List α) (r r' : List Bool), encList e l ++ r = encList e l' ++ r' → l = l' ∧ r = r' := by
  intro l
  induction l with
  | nil =>
    intro l' r r' h
    cases l' with
    | nil => simpa [encList] using h
    | cons b l' => simp [encList] at h
  | cons a l ih =>
    intro l' r r' h
    cases l' with
    | nil => simp [encList] at h
    | cons b l' =>
      simp only [encList, List.flatMap_cons, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      have := he a b _ _ h
      have h2 := ih l' r r' (by simpa [encList, List.append_assoc] using this.2)
      exact ⟨by rw [this.1, h2.1], h2.2⟩

theorem ci_encGate_pf (g g' : Gate) (r r' : List Bool) (h : encGate g ++ r = encGate g' ++ r') :
    g = g' ∧ r = r' := by
  cases g <;> cases g' <;> simp only [encGate, List.append_assoc] at h <;>
    first
    | (have h0 := ci_encNat_pf _ _ _ _ h; simp at h0; done)
    | skip
  all_goals
    first
    | (have h0 := ci_encNat_pf _ _ _ _ h
       have h1 := ci_encNat_pf _ _ _ _ h0.2
       exact ⟨by rw [h1.1], h1.2⟩)
    | (have h0 := ci_encNat_pf _ _ _ _ h
       have h1 := ci_encRat_pf _ _ _ _ h0.2
       exact ⟨by rw [h1.1], h1.2⟩)
    | (have h0 := ci_encNat_pf _ _ _ _ h
       have h1 := ci_encNat_pf _ _ _ _ h0.2
       have h2 := ci_encNat_pf _ _ _ _ h1.2
       exact ⟨by rw [h1.1, h2.1], h2.2⟩)

theorem ci_main (N N' : ℕ) (C C' : Circuit)
    (h : encNat N ++ encCircuit C = encNat N' ++ encCircuit C') : N = N' ∧ C = C' := by
  have h0 := ci_encNat_pf _ _ _ _ h
  refine ⟨h0.1, ?_⟩
  have h1 := h0.2
  unfold encCircuit at h1
  simp only [List.append_assoc] at h1
  have h2 := ci_encNat_pf _ _ _ _ h1
  have h3 := ci_encList_pf encGate ci_encGate_pf _ _ _ _ h2.2
  have h4 := ci_encList_pf encNat ci_encNat_pf _ _ [] [] (by simpa using h3.2)
  cases C; cases C'
  simp only at h2 h3 h4
  rw [h2.1, h3.1, h4.1]

end ProperEqExtensive.PPADRedCI

open ProperEqExtensive in
theorem solution (N N' : ℕ) (C C' : Circuit)
    (h : encNat N ++ encCircuit C = encNat N' ++ encCircuit C') : N = N' ∧ C = C' :=
  ProperEqExtensive.PPADRedCI.ci_main N N' C C' h
