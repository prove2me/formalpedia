-- Prove2me | Definitions.hex_7f.hex_12.Def_RNotes_PartI_Chapter17_TruncatedResidue
-- name    : RNotes_PartI_Chapter17_TruncatedResidue
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:56:21.793639+00:00
-- url     : https://prove2.me/theorems/7f124183-d9d7-55ab-a2bd-67d725ac1134
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.TruncatedResidue
-- statement:
--   Support module `RNotes.PartI.Chapter17.TruncatedResidue` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 34 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.TruncatedResidue of the rnote repository at 4d5ddaa8.

import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Truncated evaluation of integer power series at a power of two

Fix a cutoff `N` and a number of bits `B`. Truncating an integer power series at
degree `N` and evaluating the truncation at `2^B` gives a ring homomorphism
`residueHom N B` from `ℤ⟦X⟧` to `ZMod (2^(B*(N+1)))`: the image of `X` has
vanishing `(N+1)`-st power, so the terms of degree above `N` produced by a
product die modulo `2^(B*(N+1))` (Kronecker substitution).

The residue determines the first `N+1` coefficients whenever they are known to
be smaller than `2^B` in absolute value (`coeff_eq_zero_of_residue`). Such bounds
are propagated through sums and products by the `CoeffBound` lemmas; by Euler's
pentagonal theorem every coefficient of `(q^d;q^d)_∞` is `-1`, `0` or `1`
(`coeffBound_eta`), and the residue of `(q^d;q^d)_∞` is the residue of the
finite product `∏ (1 - q^(d*k))` with `d*k ≤ N + d` (`residueHom_eta`).
-/

namespace RNotes.PartI.Chapter17.TruncatedResidue

open scoped BigOperators

noncomputable section

/-! ## Coefficient bounds -/

/-- Every coefficient of `p` of degree at most `N` has absolute value at most `K`. -/
def CoeffBound (N : ℕ) (p : PowerSeries ℤ) (K : ℤ) : Prop :=
  ∀ n ≤ N, |PowerSeries.coeff n p| ≤ K

/-- A coefficient of degree at most `N` of a product is a sum of at most `N+1` products. -/
def mulFactor (N : ℕ) : ℤ := (N:ℤ)+1

/-- Coefficient bound for an `a`-th power of a series with coefficient bound `K`. -/
def powBound (N : ℕ) (K : ℤ) : ℕ → ℤ
  | 0 => 1
  | a+1 => mulFactor N*(powBound N K a*K)

section Bounds

variable {N : ℕ} {p q : PowerSeries ℤ} {K K' : ℤ}

theorem CoeffBound.nonneg (h : CoeffBound N p K) : 0 ≤ K :=
  (abs_nonneg _).trans (h 0 (Nat.zero_le _))

theorem coeffBound_add (hp : CoeffBound N p K) (hq : CoeffBound N q K') :
    CoeffBound N (p+q) (K+K') := by
  intro n hn
  rw [map_add]
  have h1 := abs_le.mp (hp n hn)
  have h2 := abs_le.mp (hq n hn)
  exact abs_le.mpr ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩

theorem coeffBound_sub (hp : CoeffBound N p K) (hq : CoeffBound N q K') :
    CoeffBound N (p-q) (K+K') := by
  intro n hn
  rw [map_sub]
  have h1 := abs_le.mp (hp n hn)
  have h2 := abs_le.mp (hq n hn)
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩

theorem coeffBound_mul (hp : CoeffBound N p K) (hq : CoeffBound N q K') :
    CoeffBound N (p*q) (mulFactor N*(K*K')) := by
  intro n hn
  have hK := hp.nonneg
  have hK' := hq.nonneg
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => K*K') ?_).trans ?_
  · intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (abs_mul _ _).trans_le (mul_le_mul (hp j (hj'.trans hn))
      (hq (n-j) ((Nat.sub_le n j).trans hn)) (abs_nonneg _) hK)
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hK hK')
    unfold mulFactor
    exact_mod_cast Nat.succ_le_succ hn

theorem coeffBound_natMul (c : ℕ) (hp : CoeffBound N p K) :
    CoeffBound N ((c:PowerSeries ℤ)*p) ((c:ℤ)*K) := by
  intro n hn
  have he : PowerSeries.C (c:ℤ) = (c:PowerSeries ℤ) := by simp only [map_natCast]
  rw [← he,PowerSeries.coeff_C_mul,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (hp n hn) (Nat.cast_nonneg c)

theorem coeffBound_one : CoeffBound N 1 1 := by
  intro n _
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp

theorem coeffBound_X_pow (s : ℕ) : CoeffBound N (PowerSeries.X^s) 1 := by
  intro n _
  rw [PowerSeries.coeff_X_pow]
  split_ifs <;> simp

theorem coeffBound_pow (hp : CoeffBound N p K) :
    ∀ a : ℕ, CoeffBound N (p^a) (powBound N K a)
  | 0 => by
    simp only [pow_zero,powBound]
    exact coeffBound_one
  | a+1 => by
    simp only [pow_succ,powBound]
    exact coeffBound_mul (coeffBound_pow hp a) hp

end Bounds

/-- The pentagonal signs are `-1`, `0` or `1`. -/
theorem abs_pentagonalSign_le (n : ℕ) :
    |RNotesQseries.PartI.Ch04Franklin.pentagonalSign n| ≤ 1 := by
  unfold RNotesQseries.PartI.Ch04Franklin.pentagonalSign
  split
  · simp [abs_pow]
  · split
    · simp [abs_pow]
    · simp

/-- By Euler's pentagonal theorem every coefficient of `(q^d;q^d)_∞` is `-1`, `0` or `1`. -/
theorem coeffBound_eta (N d : ℕ) (hd : d ≠ 0) :
    CoeffBound N (PowerSeries.expand d hd (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ)) 1 := by
  intro n _
  rw [PowerSeries.coeff_expand]
  split_ifs
  · rw [RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_pentagonalSign]
    simpa only [Int.cast_id] using abs_pentagonalSign_le (n/d)
  · simp

/-! ## The residue homomorphism -/

/-- The modulus `2^(B*(N+1))`. It is irreducible so that elaboration never
evaluates it; `residueModulus_eq` gives its value. -/
@[irreducible] def residueModulus (N B : ℕ) : ℕ := 2^(B*(N+1))

theorem residueModulus_eq (N B : ℕ) : residueModulus N B = 2^(B*(N+1)) := by
  rw [residueModulus]

theorem residueModulus_pos (N B : ℕ) : 0 < residueModulus N B := by
  rw [residueModulus_eq]
  exact Nat.two_pow_pos _

/-- The image `2^B` of `X`. -/
def digitBase (N B : ℕ) : ZMod (residueModulus N B) := 2^B

theorem digitBase_pow (N B s : ℕ) :
    digitBase N B^s = (2:ZMod (residueModulus N B))^(B*s) := by
  rw [digitBase,pow_mul]

theorem digitBase_pow_succ (N B : ℕ) : digitBase N B^(N+1) = 0 := by
  have h : ((residueModulus N B : ℕ) : ZMod (residueModulus N B)) =
      ((2^(B*(N+1)) : ℕ) : ZMod (residueModulus N B)) :=
    congrArg (fun m : ℕ => (m : ZMod (residueModulus N B))) (residueModulus_eq N B)
  rw [ZMod.natCast_self,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [digitBase_pow]
  exact h.symm

/-- Truncate at degree `N` and evaluate at `2^B`. -/
def residue (N B : ℕ) (p : PowerSeries ℤ) : ZMod (residueModulus N B) :=
  (PowerSeries.trunc (N+1) p).eval₂ (Int.castRingHom _) (digitBase N B)

/-- A polynomial and its truncation at degree `N` have the same value at `2^B`. -/
theorem eval₂_trunc_coe (N B : ℕ) (P : Polynomial ℤ) :
    (PowerSeries.trunc (N+1) (P : PowerSeries ℤ)).eval₂ (Int.castRingHom _) (digitBase N B) =
      P.eval₂ (Int.castRingHom (ZMod (residueModulus N B))) (digitBase N B) := by
  obtain ⟨Q,hQ⟩ : (Polynomial.X^(N+1) : Polynomial ℤ) ∣
      P-PowerSeries.trunc (N+1) (P : PowerSeries ℤ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub,PowerSeries.coeff_trunc,if_pos hd,Polynomial.coeff_coe,sub_self]
  have hP : P = PowerSeries.trunc (N+1) (P : PowerSeries ℤ)+Polynomial.X^(N+1)*Q := by
    rw [← hQ]
    ring
  conv_rhs => rw [hP]
  rw [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X_pow,digitBase_pow_succ,
    zero_mul,add_zero]

/-- Truncated evaluation is a ring homomorphism. -/
def residueHom (N B : ℕ) : PowerSeries ℤ →+* ZMod (residueModulus N B) where
  toFun := residue N B
  map_one' := by
    simp only [residue,PowerSeries.trunc_one,Polynomial.eval₂_one]
  map_mul' p q := by
    simp only [residue]
    rw [← PowerSeries.trunc_trunc_mul_trunc,← Polynomial.coe_mul,eval₂_trunc_coe,
      Polynomial.eval₂_mul]
  map_zero' := by
    simp only [residue,map_zero,Polynomial.eval₂_zero]
  map_add' p q := by
    simp only [residue,map_add,Polynomial.eval₂_add]

theorem residueHom_apply (N B : ℕ) (p : PowerSeries ℤ) :
    residueHom N B p = residue N B p := rfl

theorem residueHom_X (N B : ℕ) (hN : 1 ≤ N) :
    residueHom N B PowerSeries.X = digitBase N B := by
  rw [residueHom_apply,residue,PowerSeries.trunc_X_of (n := N+1) (by omega),
    Polynomial.eval₂_X]

/-- The residue only depends on the coefficients of degree at most `N`. -/
theorem residueHom_congr (N B : ℕ) {p q : PowerSeries ℤ}
    (h : ∀ n ≤ N, PowerSeries.coeff n p = PowerSeries.coeff n q) :
    residueHom N B p = residueHom N B q := by
  rw [residueHom_apply,residueHom_apply,residue,residue]
  congr 1
  ext m
  rw [PowerSeries.coeff_trunc,PowerSeries.coeff_trunc]
  split_ifs with hm
  · exact h m (by omega)
  · rfl

/-- The residue is the base-`2^B` number whose digits are the first coefficients. -/
theorem residueHom_eq_sum (N B : ℕ) (p : PowerSeries ℤ) :
    residueHom N B p = ((∑ i ∈ Finset.range (N+1),
      PowerSeries.coeff i p*((2:ℤ)^B)^i : ℤ) : ZMod (residueModulus N B)) := by
  rw [residueHom_apply,residue,PowerSeries.eval₂_trunc_eq_sum_range,digitBase]
  simp only [eq_intCast,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

theorem intCast_eq_zero_of_emod {M : ℕ} {t : ℤ} (h : t % (M:ℤ) = 0) :
    ((t:ℤ) : ZMod M) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd t M).mpr (Int.dvd_of_emod_eq_zero h)

/-! ## Residues of the eta factors -/

/-- A natural number representing the residue of `1 - X^m`. -/
def factorRes (N B m : ℕ) : ℕ :=
  residueModulus N B+1-2^(B*m)%residueModulus N B

theorem factorRes_cast (N B m : ℕ) :
    ((factorRes N B m : ℕ) : ZMod (residueModulus N B)) = 1-digitBase N B^m := by
  have hle : 2^(B*m)%residueModulus N B ≤ residueModulus N B+1 :=
    (Nat.mod_lt _ (residueModulus_pos N B)).le.trans (Nat.le_succ _)
  unfold factorRes
  rw [Nat.cast_sub hle,Nat.cast_add,ZMod.natCast_self,ZMod.natCast_mod,Nat.cast_one,zero_add,
    Nat.cast_pow,Nat.cast_ofNat,digitBase_pow]

/-- Residue of `∏_{k<M} (1 - X^(d*(k+1)))`, reduced at every step. -/
def etaRes (N B d : ℕ) : ℕ → ℕ
  | 0 => 1
  | M+1 => etaRes N B d M*factorRes N B (d*(M+1))%residueModulus N B

theorem etaRes_cast (N B d M : ℕ) (hN : 1 ≤ N) :
    ((etaRes N B d M : ℕ) : ZMod (residueModulus N B)) =
      residueHom N B (∏ k ∈ Finset.range M, (1-PowerSeries.X^(d*(k+1)))) := by
  induction M with
  | zero => simp only [etaRes,Finset.prod_range_zero,map_one,Nat.cast_one]
  | succ M ih =>
    simp only [etaRes]
    rw [ZMod.natCast_mod,Nat.cast_mul,ih,factorRes_cast,Finset.prod_range_succ,map_mul,
      map_sub,map_one,map_pow,residueHom_X N B hN]

/-- The residue of `(q^d;q^d)_∞` is that of the product of its factors of degree
at most `N+d`. -/
theorem residueHom_eta (N B d : ℕ) (hd : d ≠ 0) (hN : 1 ≤ N) :
    residueHom N B (PowerSeries.expand d hd (RNotesQseries.PartIV.Ch19.qPochInfPS ℤ)) =
      ((etaRes N B d (N/d+1) : ℕ) : ZMod (residueModulus N B)) := by
  rw [etaRes_cast N B d _ hN]
  apply residueHom_congr
  intro n hn
  have he : (∏ k ∈ Finset.range (N/d+1), (1-PowerSeries.X^(d*(k+1))) : PowerSeries ℤ) =
      PowerSeries.expand d hd (∏ k ∈ Finset.range (N/d+1), (1-PowerSeries.X^(k+1))) := by
    simp [map_prod,map_sub,map_pow,PowerSeries.expand_X,← pow_mul]
  rw [he,PowerSeries.coeff_expand,PowerSeries.coeff_expand]
  split_ifs
  · exact RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_coeff_finite_product_of_lt ℤ
      (n/d) (N/d+1) (Nat.lt_succ_of_le (Nat.div_le_div_right hn))
  · rfl

/-! ## Reading off the coefficients -/

/-- If `b^L` divides `∑_{n<L} c n * b^n` and every `|c n| < b`, then every `c n` vanishes. -/
theorem eq_zero_of_dvd_digit_sum (b : ℤ) (hb : 0 < b) :
    ∀ (L : ℕ) (c : ℕ → ℤ), (∀ n < L, |c n| < b) →
      b^L ∣ ∑ n ∈ Finset.range L, c n*b^n → ∀ n < L, c n = 0
  | 0, _, _, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | L+1, c, hc, hd, n, hn => by
    rw [Finset.sum_range_succ'] at hd
    have hsum : ∑ i ∈ Finset.range L, c (i+1)*b^(i+1) =
        b*∑ i ∈ Finset.range L, c (i+1)*b^i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum,pow_zero,mul_one] at hd
    have h0 : c 0 = 0 := by
      have h1 : b ∣ b*∑ i ∈ Finset.range L, c (i+1)*b^i+c 0 :=
        (dvd_pow_self b (Nat.succ_ne_zero L)).trans hd
      have h2 : b ∣ c 0 := (dvd_add_right (dvd_mul_right b _)).mp h1
      exact Int.eq_zero_of_abs_lt_dvd h2 (hc 0 (Nat.succ_pos L))
    rw [h0,add_zero,pow_succ'] at hd
    have hS := (mul_dvd_mul_iff_left hb.ne').mp hd
    cases n with
    | zero => exact h0
    | succ n =>
      exact eq_zero_of_dvd_digit_sum b hb L (fun i => c (i+1))
        (fun i hi => hc (i+1) (by omega)) hS n (by omega)

/-- A series whose first `N+1` coefficients are below `2^B` in absolute value and
whose residue vanishes has vanishing coefficients up to degree `N`. -/
theorem coeff_eq_zero_of_residue (N B : ℕ) {p : PowerSeries ℤ} {K : ℤ}
    (hK : CoeffBound N p K) (hlt : K < 2^B) (hz : residueHom N B p = 0) :
    ∀ n ≤ N, PowerSeries.coeff n p = 0 := by
  intro n hn
  have hdvd : ((2:ℤ)^B)^(N+1) ∣
      ∑ i ∈ Finset.range (N+1), PowerSeries.coeff i p*((2:ℤ)^B)^i := by
    rw [residueHom_eq_sum] at hz
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (residueModulus N B)).mp hz
    have hM : ((residueModulus N B : ℕ) : ℤ) = ((2:ℤ)^B)^(N+1) := by
      rw [residueModulus_eq,← pow_mul]
      norm_cast
    rwa [hM] at h
  exact eq_zero_of_dvd_digit_sum _ (by positivity) (N+1) _
    (fun i hi => lt_of_le_of_lt (hK i (by omega)) hlt) hdvd n (by omega)

end
end RNotes.PartI.Chapter17.TruncatedResidue


