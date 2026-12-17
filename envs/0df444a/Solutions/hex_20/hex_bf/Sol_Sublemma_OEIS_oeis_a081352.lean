-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a081352
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:23.85317+00:00
-- url     : https://prove2.me/submissions/b876afd2-b7ac-4016-b889-c0e4e5b82a1a

import Mathlib
import Definitions.hex_c1.hex_53.Def_Sublemma_Rem_oeis_a081352

set_option autoImplicit false

open Problem

open Problem

lemma clear_den {A b C d k l D : ℕ} (hb : 0<b) (hd : 0<d) (hD : 0<D) :
    (A:ℚ)/b + k/D < C/d + l/D ↔ D*(A*d)+k*b*d < D*(C*b)+l*b*d := by
  rw [← Nat.cast_lt (α := ℚ)]; push_cast; field_simp

lemma reduced (a b : ℕ) (ha : 0<a) (hab : a<b) :
    ∃ k A B : ℕ, 0<k ∧ 0<A ∧ A<B ∧ a=k*A ∧ b=k*B ∧ a.gcd b=k := by
  obtain ⟨A,hA⟩ := Nat.gcd_dvd_left a b
  obtain ⟨B,hB⟩ := Nat.gcd_dvd_right a b
  refine ⟨_,A,B,Nat.gcd_pos_of_pos_left b ha,?_,?_,hA,hB,rfl⟩ <;> nlinarith

lemma scaled {a b A B k D : ℕ} (hk : 0<k) (ha : a=k*A) (hb : b=k*B)
    (hg : a.gcd b=k) : f a b D = (A:ℚ)/B+(k:ℚ)/D := by
  rw [f, hg, ha, hb]; push_cast; rw [mul_div_mul_left _ _ (by positivity)]

lemma bound {n b d k det : ℕ} (hn : 4≤n) (hb : 2≤b) (hkb : k*b+b≤n) (hnd : d≤n) (hp : 0<det)
    (heven : b=2 → d=n → n%2=0 → 2≤det) : k*b*d < threshold n*det := by
  have h0 : b = 2 → k*b % 2 = 0 := by rintro rfl; omega
  generalize k*b = x at *
  have h1 := Nat.mul_le_mul_left (threshold n) hp
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  by_cases hc : b = 2 ∧ d = 4+s ∧ (4+s)%2 = 0
  · have h2 := Nat.mul_le_mul_left (threshold (4+s)) (heven hc.1 hc.2.1 hc.2.2)
    simp only [threshold, if_pos hc.2.2, show 4+s-2 = s+2 by omega, show 4+s-1 = s+3 by omega] at *
    nlinarith [Nat.mul_le_mul (show x ≤ s+2 by omega) hnd]
  simp only [threshold, show 4+s-2 = s+2 by omega, show 4+s-1 = s+3 by omega,
    show 4+s-3 = s+1 by omega] at *
  split_ifs at * with h
  · rcases (show x ≤ s+1 ∨ (x ≤ s+2 ∧ d ≤ s+3) by omega) with h|h
    · nlinarith [Nat.mul_le_mul h hnd]
    · nlinarith [Nat.mul_le_mul h.1 h.2]
  · nlinarith [Nat.mul_le_mul (show x ≤ s+1 by omega) hnd]

lemma forward {n D : ℕ} (hn : 4≤n) (hD : 0<D) (hgood : threshold n ≤ D)
    {a b c d : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤n)
    (hc : 0<c) (hcd : c<d) (hd : d≤n) (h : before a b c d) : f a b D < f c d D := by
  rcases h with h | ⟨he,hh⟩
  · obtain ⟨k,A,B,hk,hA,hAB,rfl,rfl,hg⟩ := reduced a b ha hab
    obtain ⟨l,C,E,hl,hC,hCE,rfl,rfl,hh⟩ := reduced c d hc hcd
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    have hcross : A*E<C*B := Nat.lt_of_mul_lt_mul_left (a:=(j+1)*l) (by convert h using 1 <;> ring)
    obtain ⟨det,hde⟩ := Nat.exists_eq_add_of_lt hcross
    have := bound (b:=B) (d:=E) (k:=j) hn (by omega) (by linarith) ((Nat.le_mul_of_pos_left E hl).trans hd) det.succ_pos
      (by rintro rfl rfl _; obtain rfl : A = 1 := (by omega); omega)
    rw [scaled hk rfl rfl hg, scaled hl rfl rfl hh, clear_den (by omega) (by omega) hD, hde]
    nlinarith [Nat.mul_le_mul_right (det+1) hgood, Nat.le_mul_of_pos_left (B*E) hl]
  have : a * c.gcd d = c * a.gcd b := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, he, mul_comm a c]
  have : a.gcd b < c.gcd d := by nlinarith [Nat.gcd_pos_of_pos_left b ha]
  rw [f, f, show (a:ℚ)/b = c/d by rw [div_eq_div_iff] <;> norm_cast <;> omega]
  gcongr

lemma witness {n D k t : ℕ} (hD : 0<D) (hk : 0<k) (ht : 0<t)
    (hf : 2*k ≤ n) (hg : 2*t+1 ≤ n) (hp : preserves n D) :
    k*2*(2*t+1) < D+2*(2*t+1) := by
  have := (hp k (2*k) (t+1) (2*t+1) hk (by omega) hf (by omega) (by omega) hg).1 (.inl (by nlinarith))
  have : (t+1).gcd (2*t+1) = 1 := by simp [show 2*t+1 = t+1+t by ring]
  rw [scaled (A:=1) (B:=2) hk (by simp) (mul_comm _ _) (Nat.gcd_eq_left (dvd_mul_left _ _)),
    scaled (k:=1) (A:=t+1) (B:=2*t+1) one_pos (by simp) (by simp) this,
    clear_den two_pos (by omega) hD] at *
  nlinarith

lemma necessary {n D : ℕ} (hn : 4≤n) (hD : 0<D) (hp : preserves n D) : threshold n ≤ D := by
  obtain ⟨u, rfl|rfl⟩ : ∃ u, n = 2*u+4 ∨ n = 2*u+5 := ⟨(n-4)/2, by omega⟩
  · have := witness (k:=u+2) (t:=u+1) hD (by omega) (by omega) (by omega) (by omega) hp
    rw [threshold, if_pos (by omega), show 2*u+4-2=2*u+2 by omega, show 2*u+4-1=2*u+3 by omega]
    nlinarith
  · have := witness (k:=u+2) (t:=u+2) hD (by omega) (by omega) (by omega) (by omega) hp
    rw [threshold, if_neg (by omega), show 2*u+5-3=2*u+2 by omega]
    nlinarith

theorem solution : ∀ n : ℕ, 4≤n →
    (∀ D : ℕ, 0 < D → (preserves n D ↔ threshold n ≤ D)) ∧
    IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n) ∧
    (threshold n : ℤ) =
      ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3) := by
  intro n hn
  have iffGood (D : ℕ) (hD : 0<D) : preserves n D ↔ threshold n ≤ D :=
    ⟨necessary hn hD, fun hgood a b c d ha hab hb hc hcd hd => ⟨forward hn hD hgood ha hab hb hc hcd hd,
      fun h => by
        by_contra hnot
        by_cases rev : before c d a b
        · exact (forward hn hD hgood hc hcd hd ha hab hb rev).not_gt h
        unfold before at hnot rev
        obtain rfl : a=c := by omega
        obtain rfl := Nat.eq_of_mul_eq_mul_left ha (show a*d=a*b by omega)
        exact h.false⟩⟩
  have ht : 0<threshold n := by unfold threshold; split <;> omega
  refine ⟨iffGood, ⟨⟨ht, (iffGood _ ht).2 le_rfl⟩, fun D hD => (iffGood _ hD.1).1 hD.2⟩, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [(Nat.odd_iff.2 (by omega : (n-3)%2=1)).neg_one_pow, threshold, if_pos he]
    push_cast [Nat.cast_sub (by omega : 2≤n), Nat.cast_sub (by omega : 1≤n), Nat.cast_sub (by omega : 3≤n)]
    ring
  · rw [(Nat.even_iff.2 (by omega : (n-3)%2=0)).neg_one_pow, threshold, if_neg (by omega)]
    push_cast [Nat.cast_sub (by omega : 3≤n)]
    ring
