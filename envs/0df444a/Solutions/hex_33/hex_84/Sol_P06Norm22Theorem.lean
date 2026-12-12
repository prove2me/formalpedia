-- Prove2me | solution 1 for P06Norm22Theorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:28:14.338865+00:00
-- url     : https://prove2.me/submissions/3c81e6d3-8ab0-4d39-a56d-e6c1354ac1dc

import Definitions.hex_48.hex_ac.Def_P06Norm22
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.LinearCombination

namespace P06Norm22

/-- Every norm in the quadratic order has one of the six possible residues modulo 8. -/
private theorem residues : ∀ a b : ZMod 8,
    normMod8 a b ∈ ({0, 1, 2, 3, 4, 6} : Finset (ZMod 8)) := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide


/-- The natural square root gives lower and strict upper square bounds. -/
theorem sqrt_bounds (n : ℕ) :
    Nat.sqrt n ^ 2 ≤ n ∧ n < (Nat.sqrt n + 1) ^ 2 := by
  constructor
  · simpa [pow_two] using Nat.sqrt_le n
  · simpa [Nat.succ_eq_add_one, Nat.pow_two] using Nat.lt_succ_sqrt n

/-- In a field where 22 is nonsquare, a zero norm forces both coordinates to vanish. -/
theorem nonsquare_zero_norm (F : Type) [Field F] (d : F)
    (hn : ∀ t : F, t ^ 2 ≠ d) (a b : F)
    (h : a ^ 2 - d * b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst b
    have ha : a ^ 2 = 0 := by simpa using h
    have ha' : a * a = 0 := by simpa [pow_two] using ha
    exact ⟨mul_self_eq_zero.mp ha', rfl⟩
  · have heq : a ^ 2 = d * b ^ 2 := sub_eq_zero.mp h
    have hroot : (a / b) ^ 2 = d := by
      field_simp [hb]
      simpa [mul_comm] using heq
    exact False.elim (hn (a / b) hroot)

/-- The norm is multiplicative under the quadratic-order multiplication law. -/
theorem norm_mul (a b c d : ℤ) :
    integerNorm (a * c + 22 * b * d) (a * d + b * c) =
      integerNorm a b * integerNorm c d := by
  simp [integerNorm]
  ring

/-- The small descent element 14 + 3√22 has norm -2. -/
theorem norm_two_descent : integerNorm 14 3 = -2 := by
  norm_num [integerNorm]

/-- An even real coordinate permits exact division by 14 + 3√22. -/
theorem divide_norm_two (a b : ℤ) (ha : Even a) :
    ∃ x y : ℤ,
      a = 14 * x + 66 * y ∧
      b = 3 * x + 14 * y ∧
      integerNorm a b = -2 * integerNorm x y := by
  rcases ha with ⟨k, hk⟩
  subst a
  let x : ℤ := 33 * b - 7 * (k + k)
  let y : ℤ := 3 * k - 7 * b
  have hx : k + k = 14 * x + 66 * y := by
    dsimp [x, y]
    ring
  have hy : b = 3 * x + 14 * y := by
    dsimp [x, y]
    ring
  refine ⟨x, y, hx, hy, ?_⟩
  have hmul := norm_mul x y 14 3
  rw [norm_two_descent] at hmul
  rw [hx, hy]
  calc
    integerNorm (14 * x + 66 * y) (3 * x + 14 * y) =
        integerNorm (x * 14 + 22 * y * 3) (x * 3 + y * 14) := by
          congr 1 <;> ring
    _ = integerNorm x y * -2 := hmul
    _ = -2 * integerNorm x y := by ring

/-- A coordinate congruence permits exact division by 5 + √22. -/
theorem divide_norm_three (a b : ℤ) (h : ∃ k : ℤ, b = -a + 3 * k) :
    ∃ x y : ℤ,
      a = 5 * x + 22 * y ∧
      b = x + 5 * y ∧
      integerNorm a b = 3 * integerNorm x y := by
  rcases h with ⟨k, hk⟩
  let x : ℤ := 9 * a - 22 * k
  let y : ℤ := -2 * a + 5 * k
  have hx : a = 5 * x + 22 * y := by
    dsimp [x, y]
    ring
  have hy : b = x + 5 * y := by
    rw [hk]
    dsimp [x, y]
    ring
  refine ⟨x, y, hx, hy, ?_⟩
  have hmul := norm_mul x y 5 1
  norm_num [integerNorm] at hmul
  rw [hx, hy]
  calc
    integerNorm (5 * x + 22 * y) (x + 5 * y) =
        integerNorm (x * 5 + 22 * y * 1) (x * 1 + y * 5) := by
          congr 1 <;> ring
    _ = integerNorm x y * 3 := by simpa [integerNorm] using hmul
    _ = 3 * integerNorm x y := by ring

/-- The split-prime correction element 5 + √22 has norm 3. -/
theorem norm_three_descent : integerNorm 5 1 = 3 := by
  norm_num [integerNorm]

private def Absolute (n : ℕ) : Prop := ∃ a b : ℤ, (integerNorm a b).natAbs = n

private theorem nondegenerate {a b : ℤ} (h : integerNorm a b = 0) : a = 0 ∧ b = 0 := by
  have ns : ∀ t : ℚ, t ^ 2 ≠ 22 := by
    intro t ht
    have hs : IsSquare ((22 : ℕ) : ℚ) := ⟨t, by norm_num; nlinarith⟩
    obtain ⟨c,hc⟩ := Rat.isSquare_natCast_iff.mp hs
    by_cases hc' : c ≤ 4
    · nlinarith
    · nlinarith
  unfold integerNorm at h
  have ⟨ha,hb⟩ := nonsquare_zero_norm ℚ 22 ns a b (by exact_mod_cast h)
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

private theorem divide_two_if_even (a b : ℤ) (h : 2 ∣ integerNorm a b) :
    ∃ x y, integerNorm a b = -2 * integerNorm x y := by
  have he : Even (a^2) := by
    obtain ⟨z,hz⟩ := h
    unfold integerNorm at hz
    exact ⟨z + 11*b^2, by linarith⟩
  obtain ⟨x,y,_,_,heq⟩ := divide_norm_two a b (Int.even_pow.mp he).1
  exact ⟨x,y,heq⟩

private theorem halve {n : ℕ} (h : Absolute (2*n)) : Absolute n := by
  obtain ⟨a,b,ha⟩ := h
  have hd : (2 : ℤ) ∣ integerNorm a b := by
    apply (Int.natCast_dvd (m := 2)).mpr
    exact ⟨n,ha⟩
  obtain ⟨x,y,he⟩ := divide_two_if_even a b hd
  rw [he, Int.natAbs_mul] at ha
  exact ⟨x,y,by norm_num at ha; omega⟩

private theorem third {n : ℕ} (h : Absolute (3*n)) : Absolute n := by
  obtain ⟨a,b,ha⟩ := h
  have hd : (3 : ℤ) ∣ integerNorm a b := by
    apply (Int.natCast_dvd (m := 3)).mpr
    exact ⟨n,ha⟩
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd (integerNorm a b) 3).mpr hd
  simp only [integerNorm, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at hm
  rw [show (22 : ZMod 3) = 1 by decide, one_mul] at hm
  have hh : ∃ b' : ℤ, integerNorm a b' = integerNorm a b ∧ 3 ∣ a + b' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hm) with h | h
    · refine ⟨-b,by simp [integerNorm],?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simp [h]
    · refine ⟨b,rfl,?_⟩
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
      simp [h]
  obtain ⟨b',heq,k,hk⟩ := hh
  obtain ⟨x,y,_,_,he⟩ := divide_norm_three a b' ⟨k,by omega⟩
  rw [← heq,he,Int.natAbs_mul] at ha
  exact ⟨x,y,by norm_num at ha; omega⟩

private theorem box_bound {s : ℕ} (x y : Fin (s+1)) :
    ((x.val : ℤ) - y.val)^2 ≤ (s : ℤ)^2 := by
  have hx : (x.val : ℤ) - y.val ≤ s := by omega
  have hy : -(s : ℤ) ≤ (x.val : ℤ) - y.val := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- Find a short nonzero residue-lattice vector in a rectangle of area > p.
    Using 5p−1 in both square bounds avoids a boundary case at p = 5. -/
private theorem small_multiple {p : ℕ} (hp : p.Prime) (t : ZMod p) (ht : t^2 = 22) :
    ∃ c : ℕ, 0 < c ∧ c < 5 ∧ Absolute (c*p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  let r := Nat.sqrt (5*p-1)
  let s := Nat.sqrt ((5*p-1)/22)
  have hr : r^2 < 5*p ∧ 5*p ≤ (r+1)^2 := by
    have := sqrt_bounds (5*p-1)
    unfold r
    omega
  have hs : 22*s^2 < 5*p ∧ 5*p ≤ 22*(s+1)^2 := by
    have := sqrt_bounds ((5*p-1)/22)
    unfold s
    omega
  have area : p < (r+1)*(s+1) := by
    by_contra! h
    have low := Nat.mul_le_mul hr.2 hs.2
    have high := Nat.pow_le_pow_left h 2
    nlinarith only [low,high, Nat.mul_pos hp0 hp0]
  let f : Fin (r+1) × Fin (s+1) → ZMod p := fun z => z.1.val + t * z.2.val
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact area)
  let a := (i.1.val : ℤ) - j.1.val
  let b := (i.2.val : ℤ) - j.2.val
  have hn : integerNorm a b ≠ 0 := by
    intro h
    obtain ⟨ha,hb⟩ := nondegenerate h
    unfold a at ha
    unfold b at hb
    exact hij (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have ha : a^2 < (5:ℤ)*p :=
    (box_bound i.1 j.1).trans_lt (by exact_mod_cast hr.1)
  have hb : 22*b^2 < (5:ℤ)*p :=
    (mul_le_mul_of_nonneg_left (box_bound i.2 j.2) (by norm_num : (0:ℤ) ≤ 22)).trans_lt
      (by exact_mod_cast hs.1)
  have hsmall : (integerNorm a b).natAbs < 5*p := by
    unfold integerNorm
    have := sq_nonneg a
    have := sq_nonneg b
    omega
  have hdiv : (p:ℤ) ∣ integerNorm a b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have hab : (a : ZMod p) = -t * (b : ZMod p) := by
      dsimp [f] at he
      dsimp [a,b]
      push_cast
      linear_combination he
    unfold integerNorm
    push_cast
    rw [hab, mul_pow, neg_sq, ht, sub_self]
  obtain ⟨c,hc⟩ := Int.natCast_dvd.mp hdiv
  refine ⟨c,?_,?_,a,b,hc.trans (Nat.mul_comm _ _)⟩
  · by_contra! hc0
    have : (integerNorm a b).natAbs = 0 := by rw [hc,show c=0 by omega,mul_zero]
    exact hn (Int.natAbs_eq_zero.mp this)
  · rw [hc, Nat.mul_comm p c] at hsmall
    exact (Nat.mul_lt_mul_right hp0).mp hsmall

private theorem split_abs {p : ℕ} (hp : p.Prime) (t : ZMod p) (ht : t^2 = 22) :
    Absolute p := by
  obtain ⟨c,hp1,hp2,h⟩ := small_multiple hp t ht
  have : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · simpa using h
  · exact halve h
  · exact third h
  · exact halve (halve (by rw [← Nat.mul_assoc]; exact h))

private theorem abs_mul {n m : ℕ} (hn : Absolute n) (hm : Absolute m) : Absolute (n*m) := by
  obtain ⟨a,b,rfl⟩ := hn
  obtain ⟨c,d,rfl⟩ := hm
  exact ⟨a*c+22*b*d,a*d+b*c,by rw [norm_mul, Int.natAbs_mul]⟩

private theorem abs_of_parity {n : ℕ} (hn : n ≠ 0) (par : Parity n) : Absolute n := by
  have hone : Absolute 1 := ⟨1,0,by norm_num [integerNorm]⟩
  have hpow (p : ℕ) (hp : p ∈ n.primeFactors) : Absolute (p ^ n.factorization p) := by
    have pp := (Nat.mem_primeFactors.mp hp).1
    by_cases h : ∀ t : ZMod p, t^2 ≠ 22
    · obtain ⟨k,hk⟩ := par p pp h
      rw [hk,pow_add]
      refine ⟨↑(p^k),0,?_⟩
      simp [integerNorm,pow_two,Int.natAbs_mul]
    · obtain ⟨t,ht⟩ := not_forall_not.mp h
      have hl := split_abs pp t ht
      generalize n.factorization p = m
      induction m with
      | zero => simpa using hone
      | succ m ih => rw [pow_succ]; exact abs_mul ih hl
  have closed (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      Absolute (∏ p ∈ s, p ^ n.factorization p) := by
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      exact abs_mul (hpow p (hs (Finset.mem_insert_self _ _)))
        (ih (fun _ h => hs (Finset.mem_insert_of_mem h)))
  exact (Nat.prod_primeFactors_pow_factorization hn).symm ▸ closed n.primeFactors le_rfl

private theorem parity_of_abs (n : ℕ) (h : Absolute n) : Parity n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p hp hi
    by_cases hn : n = 0
    · simp [hn]
    by_cases hd : p ∣ n
    · obtain ⟨x,y,hxy⟩ := h
      let : Fact p.Prime := ⟨hp⟩
      have hz : (integerNorm x y : ZMod p) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd,hxy]
        exact hd
      unfold integerNorm at hz
      push_cast at hz
      obtain ⟨hx,hy⟩ := nonsquare_zero_norm (ZMod p) 22 hi x y hz
      obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
      obtain ⟨v,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
      let m := (integerNorm u v).natAbs
      have hmn : p^2 * m = n := by
        rw [show integerNorm (p*u) (p*v) = (p:ℤ)^2 * integerNorm u v by
          unfold integerNorm; ring, Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hxy
        exact hxy
      have hm : m ≠ 0 := by intro he; rw [he,mul_zero] at hmn; exact hn hmn.symm
      have hlt : m < n := by
        rw [← hmn]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) (one_lt_pow₀ hp.one_lt (by decide))
      obtain ⟨k,hk⟩ := ih m hlt ⟨u,v,rfl⟩ p hp hi
      rw [← hmn,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm,
        Finsupp.add_apply, Nat.factorization_pow_self hp,hk]
      exact ⟨1+k,by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Even.zero

private theorem mod_sign {m : ℤ} (hm : m % 2 = 1) (hr : Represents m) :
    m % 8 = 1 ∨ m % 8 = 3 := by
  obtain ⟨x,y,h⟩ := hr
  have he : (m : ZMod 8) = normMod8 x y := by
    rw [← h]
    simp [integerNorm,normMod8]
  have hh := residues x y
  rw [← he] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  have aux (k : ℤ) (e : (m : ZMod 8) = (k : ZMod 8)) : m % 8 = k % 8 :=
    (ZMod.intCast_eq_intCast_iff' m k 8).mp e
  rcases hh with h|h|h|h|h|h
  · have := aux 0 (by simpa using h); omega
  · have := aux 1 (by simpa using h); omega
  · have := aux 2 (by simpa using h); omega
  · have := aux 3 (by simpa using h); omega
  · have := aux 4 (by simpa using h); omega
  · have := aux 6 (by simpa using h); omega

private theorem signed_odd {m : ℤ} (hm : m % 2 = 1) :
    Represents m ↔ (m % 8 = 1 ∨ m % 8 = 3) ∧ Parity m.natAbs := by
  constructor
  · intro h
    refine ⟨mod_sign hm h,parity_of_abs _ ?_⟩
    obtain ⟨x,y,h⟩ := h
    exact ⟨x,y,congrArg Int.natAbs h⟩
  · rintro ⟨hs,hp⟩
    obtain ⟨x,y,h⟩ := abs_of_parity (n:=m.natAbs) (by omega) hp
    have he : integerNorm x y = m ∨ integerNorm x y = -m := by omega
    rcases he with h|h
    · exact ⟨x,y,h⟩
    · have := mod_sign (m := -m) (by omega) ⟨x,y,h⟩
      omega

private theorem times_two (n : ℤ) : Represents (-2*n) ↔ Represents n := by
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨a,b,he⟩ := divide_two_if_even x y ⟨-n,by omega⟩
    exact ⟨a,b,by omega⟩
  · rintro ⟨a,b,h⟩
    refine ⟨14*a+22*3*b,14*b+3*a,?_⟩
    rw [norm_mul,norm_two_descent,h]

private theorem strip {n : ℤ} (hn : n ≠ 0) :
    ∃ (e : ℕ) (m : ℤ), n = (-2)^e * m ∧ m % 2 = 1 ∧ (Represents n ↔ Represents m) := by
  by_cases hh : n % 2 = 1
  · exact ⟨0,n,by simp,hh,Iff.rfl⟩
  · let r := -(n / 2)
    have hr : n = -2 * r := by unfold r; omega
    have hlt : r.natAbs < n.natAbs := by omega
    obtain ⟨e,m,he,hm,hrep⟩ := strip (n:=r) (by omega)
    exact ⟨e+1,m,by rw [pow_succ',mul_assoc,← he,← hr],hm,
           (show Represents n ↔ Represents (-2*r) by rw [hr]).trans ((times_two r).trans hrep)⟩
termination_by n.natAbs

end P06Norm22

open P06Norm22

theorem solution : ∀ n : ℤ, P06Norm22.Represents n ↔ P06Norm22.Admissible n := by
  intro n
  constructor
  · intro h
    by_cases hz : n = 0
    · exact Or.inl hz
    obtain ⟨e,m,he,hm,hrep⟩ := strip hz
    exact Or.inr ⟨e,m,he,(signed_odd hm).mp (hrep.mp h)⟩
  · rintro (rfl | ⟨e,m,rfl,hs,hp⟩)
    · exact ⟨0,0,by norm_num [integerNorm]⟩
    · induction e with
      | zero => simpa using (signed_odd (m:=m) (by omega)).mpr ⟨hs,hp⟩
      | succ e ih =>
        rw [pow_succ',mul_assoc]
        exact (times_two _).mpr ih
