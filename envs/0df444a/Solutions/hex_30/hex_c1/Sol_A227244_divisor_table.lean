-- Prove2me | solution 1 for A227244.divisor_table
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:10:02.614911+00:00
-- url     : https://prove2.me/submissions/e778780c-a43c-4b1f-9aa5-0024ab36b537

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

/-! OEIS A227244. Four conjectures of Chai Wah Wu (10 July 2026).
All certificates are evaluated by the Lean kernel. -/
namespace A227244

def tower (k : ℕ) : ℕ := 2 ^ (2 ^ k)
def term (k : ℕ) : ℕ := (tower k + 1) * 2 ^ tower k - 1
def a (k : ℕ) : ℕ := (term k).minFac

private theorem large (k : ℕ) : 4 ≤ (tower k + 1) * 2 ^ tower k := by
  have ht : 1 ≤ tower k := Nat.pow_pos (by decide)
  exact Nat.mul_le_mul (show 2 ≤ tower k + 1 by omega)
    (show 2 ^ 1 ≤ 2 ^ tower k from Nat.pow_le_pow_right (by decide) ht)

private theorem oddTerm (k : ℕ) : ¬ 2 ∣ term k := by
  have ht : 0 < tower k := Nat.pow_pos (by decide)
  have he : 2 ∣ (tower k + 1) * 2 ^ tower k :=
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  rw [Nat.dvd_iff_mod_eq_zero] at he
  rw [term,Nat.dvd_iff_mod_eq_zero]
  have := large k
  omega

private theorem shorten (d t z : ℕ) (ht : 2^t ≡ 1 [MOD d]) :
    2^z ≡ 2^(z%t) [MOD d] := by
  have e := (ht.pow (z/t)).mul_left (2^(z%t))
  rw [← Nat.pow_mul,← Nat.pow_add,Nat.mod_add_div,one_pow,mul_one] at e
  exact e

-- Coordinates for index 8+i. Only small residues enter the computation.
private def state (d : ℕ) : ℕ → ℕ
  | 0 => 2^256 % d
  | i+1 => (state d i)^2 % d

private theorem state_eq (d i : ℕ) : state d i = tower (8+i) % d := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state,ih,← Nat.pow_mod,Nat.add_succ]
    unfold tower
    rw [Nat.pow_succ 2 (8+i),Nat.pow_mul]

private theorem criterion (d t i : ℕ) (hd : 1 < d) (ht : 2^t % d = 1) :
    d ∣ term (8+i) ↔ ((state d i + 1) * 2 ^ state t i) % d = 1 := by
  have h : 2^t ≡ 1 [MOD d] := ht.trans (Nat.mod_eq_of_lt hd).symm
  have hx : tower (8+i) ≡ state d i [MOD d] := by
    rw [state_eq]; exact (Nat.mod_mod _ _).symm
  have hy : 2^tower (8+i) ≡ 2^state t i [MOD d] := by
    rw [state_eq]; exact shorten d t _ h
  have he := (hx.add_right 1).mul hy
  rw [term,← Nat.modEq_iff_dvd' (show 1 ≤ (tower (8+i)+1) * 2^tower (8+i) from
    le_trans (by decide : 1 ≤ 4) (large _))]
  unfold Nat.ModEq at he ⊢
  rw [he,Nat.mod_eq_of_lt hd,eq_comm]

-- Each entry (t,L) proposes an exponent period and a joint return time.
-- The finite check verifies both, so minimality of the periods is unnecessary.
private def params : ℕ → ℕ × ℕ
  | 3 => (2, 1)
  | 5 => (4, 1)
  | 7 => (3, 2)
  | 9 => (6, 2)
  | 11 => (10, 4)
  | 13 => (12, 2)
  | 15 => (4, 1)
  | 17 => (8, 1)
  | 19 => (18, 6)
  | 21 => (6, 2)
  | 23 => (11, 20)
  | 25 => (20, 4)
  | 27 => (18, 6)
  | 29 => (28, 6)
  | 31 => (5, 4)
  | 33 => (10, 4)
  | 35 => (12, 2)
  | 37 => (36, 6)
  | 39 => (12, 2)
  | 41 => (20, 4)
  | 43 => (14, 6)
  | 45 => (12, 2)
  | 47 => (23, 110)
  | 49 => (21, 6)
  | 51 => (8, 1)
  | 53 => (52, 12)
  | 55 => (20, 4)
  | 57 => (18, 6)
  | 59 => (58, 84)
  | 61 => (60, 4)
  | 63 => (6, 2)
  | 65 => (12, 2)
  | 67 => (66, 20)
  | 69 => (22, 20)
  | 71 => (35, 12)
  | 73 => (9, 6)
  | 75 => (20, 4)
  | 77 => (30, 4)
  | 79 => (39, 12)
  | 81 => (54, 18)
  | 83 => (82, 20)
  | 85 => (8, 1)
  | 87 => (28, 6)
  | 89 => (11, 20)
  | 91 => (12, 2)
  | 93 => (10, 4)
  | 95 => (36, 6)
  | 97 => (48, 2)
  | 99 => (30, 4)
  | 101 => (100, 20)
  | 103 => (51, 8)
  | 105 => (12, 2)
  | 107 => (106, 156)
  | 109 => (36, 6)
  | 111 => (36, 6)
  | 113 => (28, 6)
  | 115 => (44, 20)
  | 117 => (12, 2)
  | 119 => (24, 2)
  | 121 => (110, 20)
  | 123 => (20, 4)
  | 125 => (100, 20)
  | 127 => (7, 6)
  | 129 => (14, 6)
  | 131 => (130, 12)
  | 133 => (18, 6)
  | 135 => (36, 6)
  | 137 => (68, 8)
  | 139 => (138, 110)
  | 141 => (46, 110)
  | 143 => (60, 4)
  | 145 => (28, 6)
  | 147 => (42, 6)
  | 149 => (148, 36)
  | _ => (1, 1)

private def hit (d r : ℕ) : Prop :=
  (d = 11 ∧ r = 1) ∨ (d = 23 ∧ r = 5) ∨ (d = 47 ∧ (r = 8 ∨ r = 11)) ∨
  (d = 59 ∧ (r = 21 ∨ r = 43)) ∨ (d = 101 ∧ r = 16) ∨
  (d = 107 ∧ r = 43) ∨ (d = 139 ∧ r = 7) ∨ (d = 149 ∧ r = 32)

private instance (d r : ℕ) : Decidable (hit d r) := by unfold hit; infer_instance

private def allBelow (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => allBelow f i && f i

private theorem get {f : ℕ → Bool} {n : ℕ} (h : allBelow f n = true) (i : ℕ)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow,Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

private def check (d : ℕ) : Bool :=
  if d ≤ 1 ∨ d % 2 = 0 then true else
  let (t,L) := params d
  decide (0 < L ∧ 2^t % d = 1 ∧ state d L = state d 0 ∧ state t L = state t 0) &&
    allBelow (fun i => decide (((state d i + 1) * 2^state t i) % d = 1 ↔
      hit d ((8+i) % L))) L

set_option maxRecDepth 4096
set_option maxHeartbeats 500000
private theorem verified : allBelow check 150 = true := by decide +kernel

private theorem cycle (d L : ℕ) (hl : 0 < L)
    (he : state d L = state d 0) (i : ℕ) : state d i = state d (i%L) := by
  have step (j : ℕ) : state d (j+L) = state d j := by
    induction j with
    | zero => simpa using he
    | succ j ih =>
      rw [Nat.succ_add j L]
      simp only [state,ih]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < L
    · rw [Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_eq_sub_mod (by omega : i ≥ L),← ih (i-L) (by omega),← step (i-L),
        Nat.sub_add_cancel (by omega)]

private theorem sound (d i : ℕ) (hd : 1 < d) (hu : d ≤ 149) (odd : d % 2 = 1) :
    d ∣ term (8+i) ↔ hit d ((8+i) % (params d).2) := by
  have hc := get verified d (by omega)
  unfold check at hc
  rw [if_neg (by omega)] at hc
  obtain ⟨t,L,hp⟩ : ∃ t L, params d = (t,L) := ⟨_,_,rfl⟩
  rw [hp] at hc ⊢
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hl,ht,hx,hy⟩,hs⟩ := hc
  have hr := get hs (i%L) (Nat.mod_lt i hl)
  simp only [decide_eq_true_eq] at hr
  rw [criterion d t i hd ht,cycle d L hl hx,cycle t L hl hy,hr]
  dsimp
  rw [Nat.add_mod 8 (i%L),Nat.mod_mod,Nat.add_mod 8 i]


/-- Complete list of odd divisors through 149, for every index at least eight. -/
private theorem divisor_table (k d : ℕ) (hk : 8 ≤ k) (lo : 1 < d) (hi : d ≤ 149)
    (odd : d % 2 = 1) :
    d ∣ term k ↔
      (d = 11 ∧ k%4 = 1) ∨ (d = 23 ∧ k%20 = 5) ∨
      (d = 47 ∧ (k%110 = 8 ∨ k%110 = 11)) ∨
      (d = 59 ∧ (k%84 = 21 ∨ k%84 = 43)) ∨
      (d = 101 ∧ k%20 = 16) ∨ (d = 107 ∧ k%156 = 43) ∨
      (d = 139 ∧ k%110 = 7) ∨ (d = 149 ∧ k%36 = 32) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sound d i lo hi odd,hit]
  constructor <;> intro H <;>
    rcases H with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ |
      ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> simp [params] at h ⊢ <;> exact h

private theorem least (k p : ℕ) (hk : 8 ≤ k) (lo : 1 < p) (hi : p ≤ 149)
    (w : p ∣ term k)
    (h11 : 11 < p → k%4 ≠ 1)
    (h23 : 23 < p → k%20 ≠ 5)
    (h47 : 47 < p → k%110 ≠ 8 ∧ k%110 ≠ 11)
    (h59 : 59 < p → k%84 ≠ 21 ∧ k%84 ≠ 43)
    (h101 : 101 < p → k%20 ≠ 16)
    (h107 : 107 < p → k%156 ≠ 43)
    (h139 : 139 < p → k%110 ≠ 7) : a k = p := by
  let d := a k
  have hn : term k ≠ 1 := by unfold term; have := large k; omega
  have hd : d.Prime := Nat.minFac_prime hn
  have hu : d ≤ p := Nat.minFac_le_of_dvd lo w
  have hv : d ∣ term k := Nat.minFac_dvd _
  have ho := hd.eq_two_or_odd.resolve_left (fun e => oddTerm k (e ▸ hv))
  have cases := (divisor_table k d hk hd.one_lt (hu.trans hi) ho).mp hv
  change d = p
  by_contra ne
  have lt := lt_of_le_of_ne hu ne
  clear_value d
  rcases cases with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ |
    ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact h11 lt h
  · exact h23 lt h
  · exact h.elim (h47 lt).1 (h47 lt).2
  · exact h.elim (h59 lt).1 (h59 lt).2
  · exact h101 lt h
  · exact h107 lt h
  · exact h139 lt h
  · exact (not_lt_of_ge hi) lt

set_option maxHeartbeats 100000

private theorem conjecture1 (n : ℕ) : a (20*n+16) = 101 := by
  apply least _ _ (by omega) (by decide) (by decide)
  · apply (divisor_table _ _ (by omega) (by decide) (by decide) (by decide)).mpr
    simp
  all_goals omega

private theorem conjecture2 (n : ℕ) : a (220*n+8) = 47 := by
  apply least _ _ (by omega) (by decide) (by decide)
  · apply (divisor_table _ _ (by omega) (by decide) (by decide) (by decide)).mpr
    simp
    omega
  all_goals omega


private theorem avoid (k d r g : ℕ) (hg : g ∣ d) (hne : k%g ≠ r%g) :
    k%d ≠ r := fun e => hne (by rw [← e,Nat.mod_mod_of_dvd _ hg])

private theorem conjecture3 (n : ℕ)
    (h1 : ∀ j : ℕ, 72*n+32 ≠ 20*j+16)
    (h2 : ∀ j : ℕ, 72*n+32 ≠ 220*j+8) : a (72*n+32) = 149 := by
  have four : (72*n+32)%4 = 0 := by omega
  apply least _ _ (by omega) (by decide) (by decide)
  · apply (divisor_table _ _ (by omega) (by decide) (by decide) (by decide)).mpr
    simp
    omega
  · intro; omega
  · intro; exact avoid _ _ _ 4 (by decide) (by omega)
  · intro
    refine ⟨?_,avoid _ _ _ 2 (by decide) (by omega)⟩
    intro e
    have q := Nat.mod_add_div (72*n+32) 110
    rw [e] at q
    apply h2 (((72*n+32)/110)/2)
    omega
  · intro
    exact ⟨avoid _ _ _ 4 (by decide) (by omega),avoid _ _ _ 4 (by decide) (by omega)⟩
  · intro _ e
    have q := Nat.mod_add_div (72*n+32) 20
    rw [e] at q
    exact h1 ((72*n+32)/20) (by omega)
  · intro; exact avoid _ _ _ 4 (by decide) (by omega)
  · intro; exact avoid _ _ _ 2 (by decide) (by omega)

private theorem exception (n : ℕ) : (168*n+43)%110 = 11 ↔ n%55 = 26 := by
  have h : (168*n+43)%110 = (168*(n%55)+43)%110 := by
    have eq : 168*n+43 = (168*(n%55)+43) + 110*(84*(n/55)) := by
      have := Nat.mod_add_div n 55
      omega
    rw [eq,Nat.add_mul_mod_self_left]
  rw [h]
  have H : ∀ i : Fin 55, (168*i.val+43)%110 = 11 ↔ i.val = 26 := by decide +kernel
  exact H ⟨n%55,Nat.mod_lt _ (by decide)⟩

private theorem conjecture4 (n : ℕ) (hn : n%55 ≠ 26) : a (168*n+43) = 59 := by
  apply least _ _ (by omega) (by decide) (by decide)
  · apply (divisor_table _ _ (by omega) (by decide) (by decide) (by decide)).mpr
    simp
    omega
  · intro; omega
  · intro; exact avoid _ _ _ 4 (by decide) (by omega)
  · intro; exact ⟨avoid _ _ _ 2 (by decide) (by omega),fun e => hn ((exception n).mp e)⟩
  all_goals omega


/-- The excluded case in Conjecture 4 also has a fixed least prime factor. -/
private theorem fourth_complete (n : ℕ) :
    a (168*n+43) = if n%55 = 26 then 47 else 59 := by
  split
  · next e =>
    apply least _ _ (by omega) (by decide) (by decide)
    · apply (divisor_table _ _ (by omega) (by decide) (by decide) (by decide)).mpr
      simp [ (exception n).mpr e ]
    · intro; omega
    · intro; exact avoid _ _ _ 4 (by decide) (by omega)
    all_goals omega
  · next e => exact conjecture4 n e

/-- Resolve both exclusions in Conjecture 3 explicitly. -/
private theorem third_complete (n : ℕ) :
    a (72*n+32) = if n%5 = 2 then 101 else if n%55 = 18 then 47 else 149 := by
  have q5 := Nat.mod_add_div n 5
  have q55 := Nat.mod_add_div n 55
  split
  · next he =>
    rw [show 72*n+32 = 20*(18*(n/5)+8)+16 by omega]
    exact conjecture1 _
  · next h5 =>
    split
    · next he =>
      rw [show 72*n+32 = 220*(18*(n/55)+6)+8 by omega]
      exact conjecture2 _
    · next h55 =>
      apply conjecture3
      · intro j hj
        have h : n%5 = 2 := by omega
        contradiction
      · intro j hj
        have h : n = 55*(n-3*j) + 18 := by omega
        apply h55
        rw [h,Nat.add_comm, Nat.add_mul_mod_self_left]

end A227244

theorem solution (k d : ℕ) (hk : 8 ≤ k) (lo : 1 < d) (hi : d ≤ 149) (odd : d % 2 = 1) :
    d ∣ ((2 ^ (2 ^ (k)) + 1) * 2 ^ (2 ^ (2 ^ (k))) - 1 : ℕ) ↔
      (d = 11 ∧ k % 4 = 1) ∨ (d = 23 ∧ k % 20 = 5) ∨
      (d = 47 ∧ (k % 110 = 8 ∨ k % 110 = 11)) ∨
      (d = 59 ∧ (k % 84 = 21 ∨ k % 84 = 43)) ∨
      (d = 101 ∧ k % 20 = 16) ∨ (d = 107 ∧ k % 156 = 43) ∨
      (d = 139 ∧ k % 110 = 7) ∨ (d = 149 ∧ k % 36 = 32) :=
  A227244.divisor_table k d hk lo hi odd
