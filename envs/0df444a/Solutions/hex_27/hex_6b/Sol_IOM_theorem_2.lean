-- Prove2me | solution 1 for IOM.theorem_2
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-11-27T21:28:11.270834+00:00
-- url     : https://prove2.me/submissions/73e43235-7d3f-4080-ba17-1b226db6738a

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

section
set_option maxRecDepth 100000

namespace GF2N

open Polynomial

noncomputable def P : ℕ → (ZMod 2)[X]
  | 0 => 0
  | n + 1 => (if (n + 1) % 2 = 1 then 1 else 0) + X * P ((n + 1) / 2)
decreasing_by omega

theorem P_zero : P 0 = 0 := by rw [P]

theorem P_eq (n : ℕ) : P n = (if n % 2 = 1 then 1 else 0) + X * P (n / 2) := by
  cases n with
  | zero => simp [P_zero]
  | succ n => rw [P]

theorem xor_mod_two (a b : ℕ) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hc | hc <;>
  simp [ha, hb, hc] at h ⊢

theorem P_xor : ∀ (a b : ℕ), P (a ^^^ b) = P a + P b := by
  intro a b
  obtain ⟨s, h⟩ : ∃ s, a + b = s := ⟨_, rfl⟩
  induction s using Nat.strong_induction_on generalizing a b with | _ s ih =>
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp [P_zero]
  · have hlt : a / 2 + b / 2 < s := by omega
    rw [P_eq (a ^^^ b), P_eq a, P_eq b, Nat.xor_div_two,
      ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl, xor_mod_two]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      simpa using CharP.cast_eq_zero (ZMod 2)[X] 2
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb] <;> first | ring1 | linear_combination (-1 : (ZMod 2)[X]) * h2

theorem P_two_mul (n : ℕ) : P (2 * n) = X * P n := by
  rw [P_eq (2 * n)]
  simp

theorem P_shiftLeft (a k : ℕ) : P (a <<< k) = P a * X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.shiftLeft_succ, P_two_mul, ih]; ring

theorem P_one : P 1 = 1 := by
  rw [P_eq]; simp [P_zero]


/-- Carry-less multiplication with fuel. -/
def cmulF : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ (cmulF n a (b / 2) <<< 1)

theorem P_cmulF : ∀ (n a b : ℕ), b < 2 ^ n → P (cmulF n a b) = P a * P b := by
  intro n
  induction n with
  | zero =>
    intro a b hb
    have : b = 0 := by simpa using hb
    subst this
    simp [cmulF, P_zero]
  | succ n ih =>
    intro a b hb
    have hb2 : b / 2 < 2 ^ n := by rw [pow_succ] at hb; omega
    rw [cmulF, P_xor, P_shiftLeft, ih a (b / 2) hb2, P_eq b]
    by_cases h : b % 2 = 1 <;> simp [h, P_zero] <;> ring

/-- Reduction modulo the polynomial `fN` of degree `128`, with fuel. -/
def redF (fN : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | i + 1, n => redF fN i (if n.testBit (128 + i) then n ^^^ (fN <<< i) else n)

theorem step_cong (fN i n : ℕ) :
    P fN ∣ P n - P (if n.testBit (128 + i) then n ^^^ (fN <<< i) else n) := by
  split_ifs
  · rw [P_xor, P_shiftLeft]
    exact ⟨-X ^ i, by ring⟩
  · simp

theorem redF_cong (fN : ℕ) : ∀ (i n : ℕ), P fN ∣ P n - P (redF fN i n) := by
  intro i
  induction i with
  | zero => intro n; simp [redF]
  | succ i ih =>
    intro n
    rw [redF]
    have := dvd_add (step_cong fN i n) (ih (if n.testBit (128 + i) then n ^^^ (fN <<< i) else n))
    rwa [sub_add_sub_cancel] at this


theorem two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  simpa using CharP.cast_eq_zero (ZMod 2)[X] 2

/-- GCM's polynomial `1 + x + x^2 + x^7 + x^128` as a number. -/
def fN : ℕ := 2 ^ 128 + 135

theorem P_fN : P fN = 1 + X + X ^ 2 + X ^ 7 + X ^ 128 := by
  have h : fN = 1 ^^^ (1 <<< 1) ^^^ (1 <<< 2) ^^^ (1 <<< 7) ^^^ (1 <<< 128) := by
    unfold fN; decide +kernel
  rw [h, P_xor, P_xor, P_xor, P_xor, P_shiftLeft, P_shiftLeft, P_shiftLeft, P_shiftLeft, P_one]
  ring

/-- One squaring modulo `fN`. -/
def sqr (a : ℕ) : ℕ := redF fN 128 (cmulF 128 a a)

def stepS (s : ℕ × Bool) : ℕ × Bool :=
  match s with
  | (v, ok) => (sqr v, ok && decide (v < 2 ^ 128))

/-- `chain k` is `x^(2^k) mod fN`, with a flag recording that every intermediate value
fitted in 128 bits. -/
def chain : ℕ → ℕ × Bool
  | 0 => (2, true)
  | k + 1 => stepS (chain k)

theorem P_two : P 2 = X := by
  have := P_two_mul 1
  rw [P_one] at this; simpa using this

theorem chain_cong : ∀ k, (chain k).2 = true → P fN ∣ P (chain k).1 - X ^ 2 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [chain, P_two]
  | succ k ih =>
    intro h
    rcases hc : chain k with ⟨v, ok⟩
    have h' : (chain (k + 1)).2 = true := h
    simp only [chain, hc, stepS, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨hok, hv⟩ := h'
    have ih' := ih (by simp [hc, hok])
    rw [hc] at ih'
    simp only [chain, hc, stepS]
    have h1 := redF_cong fN 128 (cmulF 128 v v)
    rw [P_cmulF 128 v v (by simpa using hv), sqr] at *
    have h2 : P fN ∣ P v * P v - (X ^ 2 ^ k) * (X ^ 2 ^ k) := by
      have : P v * P v - (X ^ 2 ^ k) * (X ^ 2 ^ k) = (P v - X ^ 2 ^ k) * (P v + X ^ 2 ^ k) := by ring
      rw [this]; exact dvd_mul_of_dvd_left ih' _
    have h3 := dvd_sub h2 h1
    have e : (X : (ZMod 2)[X]) ^ 2 ^ (k + 1) = (X ^ 2 ^ k) * (X ^ 2 ^ k) := by rw [pow_succ, pow_mul, sq]
    rw [e]
    have e2 : P v * P v - X ^ 2 ^ k * X ^ 2 ^ k - (P v * P v - P (redF fN 128 (cmulF 128 v v))) =
        P (redF fN 128 (cmulF 128 v v)) - X ^ 2 ^ k * X ^ 2 ^ k := by ring
    rwa [e2] at h3

theorem chain128 : chain 128 = (2, true) := by decide +kernel


theorem chain_cong_fst (k v : ℕ) (hc : chain k = (v, true)) : P fN ∣ P v - X ^ 2 ^ k := by
  have := chain_cong k (by rw [hc])
  rwa [hc] at this

theorem dvd_big : P fN ∣ P 2 - X ^ 2 ^ 128 := chain_cong_fst 128 2 chain128

structure St where
  r0 : ℕ
  u0 : ℕ
  v0 : ℕ
  r1 : ℕ
  u1 : ℕ
  v1 : ℕ

def eStep (s : St) : St :=
  if s.r1 = 0 then s
  else if s.r0 ≠ 0 ∧ Nat.log2 s.r1 ≤ Nat.log2 s.r0 then
    { s with
      r0 := s.r0 ^^^ (s.r1 <<< (Nat.log2 s.r0 - Nat.log2 s.r1))
      u0 := s.u0 ^^^ (s.u1 <<< (Nat.log2 s.r0 - Nat.log2 s.r1))
      v0 := s.v0 ^^^ (s.v1 <<< (Nat.log2 s.r0 - Nat.log2 s.r1)) }
  else ⟨s.r1, s.u1, s.v1, s.r0, s.u0, s.v0⟩

def eucF : ℕ → St → St
  | 0, s => s
  | n + 1, s => eucF n (eStep s)

/-- The Bezout invariant for `F = P fN` and `H = P hN`. -/
def Inv (hN : ℕ) (s : St) : Prop :=
  P s.r0 = P s.u0 * P fN + P s.v0 * P hN ∧ P s.r1 = P s.u1 * P fN + P s.v1 * P hN

theorem eStep_inv (hN : ℕ) (s : St) (h : Inv hN s) : Inv hN (eStep s) := by
  obtain ⟨h0, h1⟩ := h
  unfold eStep
  split_ifs with ha hb
  · exact ⟨h0, h1⟩
  · simp only [Inv, P_xor, P_shiftLeft]
    refine ⟨?_, h1⟩
    rw [h0, h1]; ring
  · exact ⟨h1, h0⟩

theorem eucF_inv (hN : ℕ) : ∀ (n : ℕ) (s : St), Inv hN s → Inv hN (eucF n s) := by
  intro n
  induction n with
  | zero => intro s h; exact h
  | succ n ih => intro s h; exact ih _ (eStep_inv hN s h)

/-- `H = x^(2^64) + x mod fN`. -/
def hN : ℕ := (chain 64).1 ^^^ 2

def eucFinal : St := eucF 700 ⟨fN, 1, 0, hN, 0, 1⟩

theorem euc_ok : (eucFinal.r0 = 1 ∨ eucFinal.r1 = 1) := by
  unfold eucFinal hN
  decide +kernel

theorem coprime_hN : IsCoprime (P fN) (P hN) := by
  have hinv := eucF_inv hN 700 ⟨fN, 1, 0, hN, 0, 1⟩ (by
    simp [Inv, P_one, P_zero])
  change Inv hN eucFinal at hinv
  rcases euc_ok with h | h
  · refine ⟨P eucFinal.u0, P eucFinal.v0, ?_⟩
    have := hinv.1
    rw [h, P_one] at this
    linear_combination -this
  · refine ⟨P eucFinal.u1, P eucFinal.v1, ?_⟩
    have := hinv.2
    rw [h, P_one] at this
    linear_combination -this


theorem chain64_ok : (chain 64).2 = true := by decide +kernel

theorem coprime_aux (F v Y c : (ZMod 2)[X]) (hc : v - Y = F * c)
    (cop : IsCoprime F (v + X)) : IsCoprime F (Y - X) := by
  have e : Y - X = (v + X) + F * (-c) := by
    linear_combination (-1 : (ZMod 2)[X]) * hc + (-X) * two_eq_zero
  rw [e]
  exact cop.add_mul_left_right (-c)

theorem coprime_64 : IsCoprime (P fN) (X ^ 2 ^ 64 - X) := by
  have hp : ∀ p : ℕ × Bool, p.2 = true → p = (p.1, true) := by
    rintro ⟨v, ok⟩ h
    simp at h
    simp [h]
  have h1 := chain_cong_fst 64 (chain 64).1 (hp _ chain64_ok)
  obtain ⟨c, hc⟩ := h1
  have cop : IsCoprime (P fN) (P (chain 64).1 + X) := by
    have := coprime_hN
    rwa [hN, P_xor, P_two] at this
  exact coprime_aux _ _ _ c hc cop

theorem dvd_flip (F v Y : (ZMod 2)[X]) (hv : v = X) (h : F ∣ v - Y) : F ∣ Y - X := by
  subst hv; exact dvd_sub_comm.1 h

theorem dvd_128 : P fN ∣ X ^ 2 ^ 128 - X := dvd_flip _ _ _ P_two dvd_big

theorem natDegree_P_fN : (P fN).natDegree = 128 := by
  rw [P_fN]; compute_degree!

theorem P_fN_ne : P fN ≠ 0 := by
  intro h; have := natDegree_P_fN; rw [h] at this; simp at this

theorem irreducible_P_fN : Irreducible (P fN) := by
  have hnu : ¬ IsUnit (P fN) := by
    intro h; have := Polynomial.natDegree_eq_zero_of_isUnit h
    rw [natDegree_P_fN] at this; omega
  obtain ⟨g, hg, hgd⟩ := WfDvdMonoid.exists_irreducible_factor hnu P_fN_ne
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have key : ∀ n : ℕ, g.natDegree ∣ n ↔ g ∣ (X : (ZMod 2)[X]) ^ 2 ^ n - X := by
    intro n
    have := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)
    rwa [hcard] at this
  have hdeg : g.natDegree ∣ 128 := (key 128).2 (hgd.trans dvd_128)
  have hgne : g ≠ 0 := hg.ne_zero
  by_cases h : g.natDegree = 128
  · obtain ⟨c, hc⟩ := hgd
    have hcne : c ≠ 0 := by rintro rfl; simp at hc; exact P_fN_ne hc
    have hd := natDegree_P_fN
    rw [hc, Polynomial.natDegree_mul hgne hcne, h] at hd
    have hc0 : c.natDegree = 0 := by omega
    have hu : IsUnit c := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hcne, hc0]; rfl
    rw [hc]
    exact (irreducible_mul_isUnit hu).2 hg
  · exfalso
    have h64 : g.natDegree ∣ 64 := by
      have : g.natDegree ∣ 2 ^ 7 := by simpa using hdeg
      obtain ⟨j, hj, hj2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
      rw [hj2]
      have : j ≠ 7 := by rintro rfl; apply h; simpa using hj2
      exact (pow_dvd_pow 2 (by omega : j ≤ 6)).trans (by norm_num)
    exact hg.not_isUnit (coprime_64.isUnit_of_dvd' hgd ((key 64).1 h64))

end GF2N

theorem IOM.Thm2D.gcmPoly_irr : Irreducible IOM.gcmPoly := by
  have h : IOM.gcmPoly = GF2N.P GF2N.fN := by rw [GF2N.P_fN]; rfl
  rw [h]
  exact GF2N.irreducible_P_fN
end

section
namespace GhashRemark

open Polynomial

-- The helpers `polyOf`, `phi` below follow the AES-GCM pilot bridge (aes-gcm-pilot, Ghash.lean).

noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem phi_inj {a b : BitVec 128} (h : phi a = phi b) : a = b := by
  apply BitVec.eq_of_getMsbD_eq; intro j hj
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_phi] at this
  cases ha : a.getMsbD j <;> cases hb : b.getMsbD j <;> simp_all

theorem toPoly_eq (a : IOM.Block) : IOM.toPoly a = phi a := by
  unfold IOM.toPoly phi polyOf
  rw [← Fin.sum_univ_eq_sum_range (fun i => if a.getMsbD i then (X : (ZMod 2)[X]) ^ i else 0)]

theorem natDegree_gcmPoly : IOM.gcmPoly.natDegree = 128 := by
  unfold IOM.gcmPoly; compute_degree!

theorem monic_gcmPoly : IOM.gcmPoly.Monic := by
  unfold IOM.gcmPoly; monicity!


def T (c : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * T c n + (if c n then 1 else 0)

theorem sum_eq_T (c : ℕ → Bool) (n : ℕ) :
    ∑ i ∈ Finset.range n, (if c i then 2 ^ (n - 1 - i) else 0) = T c n := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [Finset.sum_range_succ, T, ← ih, Finset.mul_sum]
    have : ∀ i ∈ Finset.range n, (if c i then 2 ^ (n + 1 - 1 - i) else 0) =
        2 * (if c i then 2 ^ (n - 1 - i) else 0) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
      rw [this]; split_ifs <;> simp [pow_succ, mul_comm]
    rw [Finset.sum_congr rfl this]
    simp

theorem testBit_T (c : ℕ → Bool) : ∀ n j, j < n → (T c n).testBit (n - 1 - j) = c j := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [T]
    by_cases hjn : j = n
    · subst hjn
      simp only [Nat.sub_self, Nat.add_sub_cancel, Nat.zero_sub, Nat.testBit_zero]
      cases c j <;> simp
    · have hj' : j < n := by omega
      have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [this, Nat.testBit_succ]
      have h2 : (2 * T c n + if c n = true then 1 else 0) / 2 = T c n := by
        split_ifs <;> omega
      rw [h2]; exact ih j hj'

theorem getMsbD_ofPoly (f : (ZMod 2)[X]) (j : ℕ) (hj : j < 128) :
    (IOM.ofPoly f).getMsbD j = decide (f.coeff j = 1) := by
  unfold IOM.ofPoly
  have hs : (∑ i : Fin 128, if f.coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0) =
      T (fun i => decide (f.coeff i = 1)) 128 := by
    rw [← sum_eq_T, ← Fin.sum_univ_eq_sum_range
      (fun i => if (fun i => decide (f.coeff i = 1)) i = true then 2 ^ (128 - 1 - i) else 0)]
    simp
  rw [hs, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat]
  have h1 : 128 - 1 - j < 128 := by omega
  have := testBit_T (fun i => decide (f.coeff i = 1)) 128 j hj
  simp only [decide_eq_true h1, decide_eq_true hj, Bool.true_and]
  exact this


theorem phi_ofPoly (f : (ZMod 2)[X]) (hf : f.natDegree ≤ 127) : phi (IOM.ofPoly f) = f := by
  ext j
  rw [coeff_phi]
  by_cases hj : j < 128
  · rw [getMsbD_ofPoly f j hj]
    generalize f.coeff j = z
    have hz : z = 0 ∨ z = 1 := by revert z; decide
    rcases hz with rfl | rfl <;> simp
  · have h1 : (IOM.ofPoly f).getMsbD j = false := by
      simp [BitVec.getMsbD_eq_getLsbD]; omega
    rw [h1, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem natDegree_lt_gmul (a b : IOM.Block) :
    ((IOM.toPoly a * IOM.toPoly b) %ₘ IOM.gcmPoly).natDegree ≤ 127 := by
  have h := natDegree_modByMonic_lt (IOM.toPoly a * IOM.toPoly b) monic_gcmPoly
    (by intro h; have := natDegree_gcmPoly; rw [h] at this; simp at this)
  rw [natDegree_gcmPoly] at h; omega

theorem phi_gmul (a b : IOM.Block) :
    phi (IOM.gmul a b) = (IOM.toPoly a * IOM.toPoly b) %ₘ IOM.gcmPoly := by
  unfold IOM.gmul
  exact phi_ofPoly _ (natDegree_lt_gmul a b)

noncomputable abbrev ι := AdjoinRoot.mk IOM.gcmPoly

noncomputable def ψ (a : IOM.Block) : AdjoinRoot IOM.gcmPoly := ι (phi a)

theorem ψ_xor (a b : IOM.Block) : ψ (a ^^^ b) = ψ a + ψ b := by
  simp [ψ, phi_xor]

theorem ψ_gmul (a b : IOM.Block) : ψ (IOM.gmul a b) = ψ a * ψ b := by
  unfold ψ
  have e : ι (IOM.toPoly a * IOM.toPoly b) = ι (phi a) * ι (phi b) := by
    rw [toPoly_eq, toPoly_eq, map_mul]
  rw [phi_gmul, ← e, AdjoinRoot.mk_eq_mk]
  refine ⟨-((IOM.toPoly a * IOM.toPoly b) /ₘ IOM.gcmPoly), ?_⟩
  have := modByMonic_add_div (IOM.toPoly a * IOM.toPoly b) IOM.gcmPoly
  linear_combination this

theorem phi_gone : phi IOM.gone = 1 := by
  ext j
  rw [coeff_phi, coeff_one]
  by_cases hj : j < 128
  · have : ∀ j < 128, IOM.gone.getMsbD j = (j == 0) := by decide
    rw [this j hj]
    by_cases h : j = 0 <;> simp [h]
  · have h1 : IOM.gone.getMsbD j = false := by
      simp [BitVec.getMsbD_eq_getLsbD]; omega
    rw [h1]; simp; omega

theorem ψ_gone : ψ IOM.gone = 1 := by simp [ψ, phi_gone]

theorem ψ_zero : ψ 0 = 0 := by
  have : phi 0 = 0 := by
    ext j; simp [coeff_phi]
  show ι (phi 0) = 0
  rw [this]; exact map_zero _

set_option maxRecDepth 20000 in
theorem ψ_inj {a b : IOM.Block} (h : ψ a = ψ b) : a = b := by
  apply phi_inj
  unfold ψ at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have h1 : (phi a - phi b).natDegree ≤ max (phi a).natDegree (phi b).natDegree :=
    natDegree_sub_le _ _
  have h2 := natDegree_phi a
  have h3 := natDegree_phi b
  have hlt : (phi a - phi b).natDegree < IOM.gcmPoly.natDegree := by
    rw [natDegree_gcmPoly]; omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
  exact sub_eq_zero.mp h0


theorem ψ_foldl_xor (l : List IOM.Block) : ∀ z, ψ (l.foldl (· ^^^ ·) z) = ψ z + (l.map ψ).sum := by
  induction l with
  | nil => intro z; simp
  | cons a l ih => intro z; simp [ih, ψ_xor, add_assoc]

theorem ψ_gpow (L : IOM.Block) (k : ℕ) : ψ (IOM.gpow L k) = ψ L ^ k := by
  unfold IOM.gpow
  induction k with
  | zero => simp [ψ_gone]
  | succ k ih => rw [Function.iterate_succ_apply', ψ_gmul, ih, pow_succ, mul_comm]

theorem ψ_fold (L : IOM.Block) (cs : List IOM.Bits) :
    ∀ (Y : IOM.Block) (n : ℕ),
    ψ (cs.foldl (fun Y Xj => IOM.gmul L (Y ^^^ IOM.Block.ofBits Xj)) Y) =
      ψ L ^ cs.length * ψ Y +
        ((cs.zipIdx n).map fun p => ψ (IOM.Block.ofBits p.1) * ψ L ^ (n + cs.length - p.2)).sum := by
  induction cs with
  | nil => intro Y n; simp
  | cons c cs ih =>
    intro Y n
    rw [List.foldl_cons, ih, ψ_gmul, ψ_xor, List.zipIdx_cons, List.map_cons, List.sum_cons,
      List.length_cons]
    have : ∀ p ∈ cs.zipIdx (n + 1),
        ψ (IOM.Block.ofBits p.1) * ψ L ^ (n + 1 + cs.length - p.2) =
          ψ (IOM.Block.ofBits p.1) * ψ L ^ (n + (cs.length + 1) - p.2) := by
      intro p _; congr 2; omega
    rw [List.map_congr_left this]
    simp only [Nat.add_sub_cancel_left]
    ring

theorem str_append (n : ℕ) (hn : n < 2 ^ 64) : IOM.str 64 0 ++ IOM.str 64 n = IOM.str 128 n := by
  apply List.ext_getElem
  · simp [IOM.str]
  · intro k h1 h2
    simp only [IOM.str, List.length_append, List.length_ofFn] at h1 h2
    simp only [IOM.str, List.getElem_append, List.getElem_ofFn, List.length_ofFn]
    split_ifs with hk
    · simp only [Nat.zero_testBit]
      symm
      apply Nat.testBit_lt_two_pow
      calc n < 2 ^ 64 := hn
        _ ≤ 2 ^ (128 - 1 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    · congr 1; omega

end GhashRemark

open GhashRemark in
theorem IOM.Thm2D.ghash_nil_eq_sum (L : IOM.Block) (N : IOM.Bits) (hN : IOM.ValidNonce N) (h96 : N.length ≠ 96) :
    let X := (N ++ IOM.zeros (128 * IOM.blockLen 128 N - N.length) ++ IOM.str 128 N.length).toChunks 128
    IOM.ghash L [] N =
      (X.zipIdx.map fun p => IOM.gmul (IOM.Block.ofBits p.1) (IOM.gpow L (X.length - p.2))).foldl (· ^^^ ·) 0 := by
  intro X
  have hlen : N.length < 2 ^ 64 := by have := hN.2; omega
  have hb : IOM.blockLen 128 ([] : IOM.Bits) = 0 := by simp [IOM.blockLen]
  have hg : IOM.ghash L [] N = (X.foldl (fun Y Xj => IOM.gmul L (Y ^^^ IOM.Block.ofBits Xj)) 0) := by
    unfold IOM.ghash
    simp only [hb, List.length_nil, IOM.zeros, List.replicate_zero, List.nil_append, mul_zero,
      Nat.sub_zero]
    simp only [X, IOM.zeros]
    rw [List.append_assoc (N ++ _), str_append _ hlen]
  apply ψ_inj
  rw [hg, ψ_fold L X 0 0, ψ_foldl_xor, ψ_zero, List.map_map]
  simp only [ψ_zero, mul_zero, zero_add, Function.comp_def, ψ_gmul, ψ_gpow]
end

section
set_option maxRecDepth 100000

namespace IOM.T2D

open IOM

variable {α : Type*}

/-! ## chunks -/

/-- Specification of `toChunks`. -/
def ch (n : ℕ) (l : List α) : List (List α) :=
  if h : l = [] ∨ n = 0 then (if l = [] then [] else [l]) else l.take n :: ch n (l.drop n)
termination_by l.length
decreasing_by
  simp only [not_or] at h
  have : l ≠ [] := h.1
  have : 0 < l.length := List.length_pos_iff.mpr this
  simp; omega

theorem ch_eq (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) : ch n l = l.take n :: ch n (l.drop n) := by
  rw [ch]; simp [hl, hn.ne']

theorem ch_nil (n : ℕ) : ch n ([] : List α) = [] := by rw [ch]; simp

theorem go_eq (n : ℕ) (hn : 0 < n) (xs : List α) :
    ∀ (acc1 : Array α) (acc2 : Array (List α)), 0 < acc1.size → acc1.size ≤ n →
      List.toChunks.go n xs acc1 acc2 = acc2.toList ++ ch n (acc1.toList ++ xs) := by
  induction xs with
  | nil =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go, List.append_nil, Array.toList_push]
    have hne : acc1.toList ≠ [] := List.ne_nil_of_length_pos (by simpa using h1)
    rw [ch_eq n hn _ hne]
    have h3 : acc1.toList.length ≤ n := by simpa using h2
    rw [List.take_of_length_le h3, List.drop_of_length_le h3, ch_nil]
  | cons x xs ih =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go]
    by_cases hs : acc1.size = n
    · have hb : (acc1.size == n) = true := by simpa using hs
      simp only [hb, if_true]
      rw [ih _ _ (by simp) (by simp; omega)]
      have hne : acc1.toList ++ x :: xs ≠ [] := by simp
      rw [ch_eq n hn _ hne]
      have h3 : acc1.toList.length = n := by simpa using hs
      have e1 : (acc1.toList ++ x :: xs).take n = acc1.toList := by
        rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (le_of_eq h3)
      have h4 : (acc1.toList ++ x :: xs).drop n = x :: xs := by
        rw [List.drop_append_of_le_length (by omega)]; simp [h3]
      rw [e1, h4]; simp
    · have hb : (acc1.size == n) = false := by simpa using hs
      simp only [hb]
      have hsz : (acc1.push x).size ≤ n := by simp; omega
      rw [ih _ _ (by simp) hsz]
      simp

theorem toChunks_eq (n : ℕ) (hn : 0 < n) (l : List α) : l.toChunks n = ch n l := by
  cases l with
  | nil => simp [List.toChunks, ch_nil]
  | cons x xs =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show List.toChunks.go (n+1) xs #[x] #[] = _
    rw [go_eq (n+1) hn xs _ _ (by simp) (by simp)]
    simp

theorem ch_spec (n : ℕ) (hn : 0 < n) : ∀ (m : ℕ) (l : List α), l.length = n * m →
    (ch n l).length = m ∧ (∀ c ∈ ch n l, c.length = n) ∧ (ch n l).flatten = l := by
  intro m
  induction m with
  | zero => intro l hl; simp at hl; subst hl; simp [ch_nil]
  | succ m ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; subst h; simp at hl; omega
    rw [ch_eq n hn l hne]
    have hd : (l.drop n).length = n * m := by simp [hl, Nat.mul_succ]
    obtain ⟨h1, h2, h3⟩ := ih _ hd
    have ht : (l.take n).length = n := by simp [hl, Nat.mul_succ]
    refine ⟨by simp [h1], ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ht
      · exact h2 c hc
    · simp [h3]


/-! ## int, str, blocks -/

theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem length_str (ℓ a : ℕ) : (str ℓ a).length = ℓ := by simp [str]

theorem getElem_str (ℓ a i : ℕ) (hi : i < (str ℓ a).length) :
    (str ℓ a)[i] = a.testBit (ℓ - 1 - i) := by
  simp [str]

theorem int_str (ℓ a : ℕ) : int (str ℓ a) = a % 2 ^ ℓ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · have h1 : ℓ - 1 - k < (str ℓ a).length := by rw [length_str]; omega
    have := int_testBit (str ℓ a) (ℓ - 1 - k) h1
    rw [length_str, getElem_str] at this
    have e : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    rw [e] at this
    rw [this]; simp [hk]
  · have := int_lt (str ℓ a)
    rw [length_str] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem int_toBits (x : Block) : int x.toBits = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have h1 : 127 - k < x.toBits.length := by rw [length_toBits]; omega
    have := int_testBit x.toBits (127 - k) h1
    rw [length_toBits, getElem_toBits, BitVec.getMsbD_eq_getLsbD] at this
    have e : 128 - 1 - (127 - k) = k := by omega
    rw [e] at this
    rw [this]
    have h128 : 127 - k < 128 := by omega
    simp [h128]
    rfl
  · have := int_lt x.toBits
    rw [length_toBits] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem ofBits_toBits (x : Block) : Block.ofBits x.toBits = x := by
  unfold Block.ofBits
  rw [int_toBits]; simp

/-! ## inc -/

/-! ## the collision set -/

/-! ## polynomials -/

open Polynomial

theorem coeff_toPoly (a : Block) (k : ℕ) :
    (toPoly a).coeff k = if k < 128 ∧ a.getMsbD k = true then 1 else 0 := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 128
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · by_cases hb : a.getMsbD k = true <;> simp [hb, hk]
    · intro j _ hj
      have : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro j _
      have : k ≠ (j : ℕ) := by have := j.2; omega
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]

theorem toPoly_xor (a b : Block) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext k
  rw [Polynomial.coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, BitVec.getMsbD_xor]
  by_cases hk : k < 128
  · cases h1 : a.getMsbD k <;> cases h2 : b.getMsbD k <;> simp [hk] <;> decide
  · simp [hk]

theorem toPoly_zero : toPoly 0 = 0 := by
  ext k; rw [coeff_toPoly]; simp


theorem sum_testBit (c : ℕ → Bool) (n : ℕ) :
    ∀ j, (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0).testBit j =
      (decide (j < n) && c (n - 1 - j)) := by
  induction n with
  | zero => intro j; simp
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range (n + 1), if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
        2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have : ∀ i ∈ Finset.range n, (if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
          2 * (if c i = true then 2 ^ (n - 1 - i) else 0) := by
        intro i hi
        have hi := Finset.mem_range.mp hi
        have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
        rw [this, pow_succ]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl this]
      simp
    rw [hs]
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases hc : c n <;> simp [hc, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0)) / 2 =
          ∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0 := by
        split_ifs <;> omega
      rw [this, ih j]
      have e : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [e]
      by_cases h : j < n <;> simp [h]

theorem getMsbD_ofPoly (f : (ZMod 2)[X]) (i : ℕ) (hi : i < 128) :
    (ofPoly f).getMsbD i = decide (f.coeff i = 1) := by
  unfold ofPoly
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [BitVec.getLsbD_ofNat]
  have h1 := sum_testBit (fun i => decide (f.coeff i = 1)) 128 (127 - i)
  rw [← Fin.sum_univ_eq_sum_range (fun i => if decide (f.coeff i = 1) = true then 2 ^ (128 - 1 - i) else 0)] at h1
  simp only [decide_eq_true_eq] at h1
  have e : 128 - 1 - (127 - i) = i := by omega
  have e2 : (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (128 - 1 - (i : ℕ)) else 0) =
      (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0) := by
    funext i; rfl
  rw [e2] at h1
  have h127 : 127 - i < 128 := by omega
  simp [hi, h127] at h1 ⊢
  rw [h1]
  simp
  rw [show 127 - (127 - i) = i by omega]


theorem zmod2_eq (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

theorem toPoly_ofPoly (f : (ZMod 2)[X]) (hf : f.degree < 128) : toPoly (ofPoly f) = f := by
  ext k
  rw [coeff_toPoly]
  by_cases hk : k < 128
  · rw [getMsbD_ofPoly f k hk]
    rcases zmod2_eq (f.coeff k) with h | h <;> simp [h, hk]
  · have : f.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le hf ?_
      exact_mod_cast (not_lt.mp hk)
    simp [hk, this]


/-! ## the field model -/

instance factIrr : Fact (Irreducible gcmPoly) := ⟨IOM.Thm2D.gcmPoly_irr⟩

abbrev K := AdjoinRoot gcmPoly

noncomputable def φ (a : Block) : K := AdjoinRoot.mk gcmPoly (toPoly a)

theorem gcmPoly_monic : gcmPoly.Monic := by
  unfold gcmPoly
  monicity!

theorem gcmPoly_natDegree : gcmPoly.natDegree = 128 := by
  unfold gcmPoly
  compute_degree!

theorem gcmPoly_degree : gcmPoly.degree = 128 := by
  rw [Polynomial.degree_eq_natDegree gcmPoly_monic.ne_zero, gcmPoly_natDegree]; rfl

theorem φ_xor (a b : Block) : φ (a ^^^ b) = φ a + φ b := by
  unfold φ; rw [toPoly_xor, map_add]

theorem φ_zero : φ 0 = 0 := by
  unfold φ; rw [toPoly_zero, map_zero]

theorem φ_inj (a b : Block) (h : φ a = φ b) : a = b := by
  unfold φ at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have hd : (toPoly a - toPoly b).degree < gcmPoly.degree := by
    rw [gcmPoly_degree]
    have := (Polynomial.degree_lt_iff_coeff_zero (toPoly a - toPoly b) 128).mpr (by
      intro m hm
      have hm' : ¬ m < 128 := by omega
      rw [Polynomial.coeff_sub, coeff_toPoly, coeff_toPoly]; simp [hm'])
    simpa using this
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hd
  have h1 : toPoly a = toPoly b := sub_eq_zero.mp h0
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have := congrArg (fun p => p.coeff i) h1
  simp only [coeff_toPoly, hi, true_and] at this
  cases ha : a.getMsbD i <;> cases hb : b.getMsbD i <;> simp_all

theorem φ_ne_zero (a : Block) (h : a ≠ 0) : φ a ≠ 0 := by
  intro h0
  exact h (φ_inj a 0 (by rw [h0, φ_zero]))

theorem φ_gmul (a b : Block) : φ (gmul a b) = φ a * φ b := by
  unfold gmul φ
  have hd : ((toPoly a * toPoly b) %ₘ gcmPoly).degree < 128 := by
    have := Polynomial.degree_modByMonic_lt (toPoly a * toPoly b) gcmPoly_monic
    rwa [gcmPoly_degree] at this
  rw [toPoly_ofPoly _ hd]
  have : AdjoinRoot.mk gcmPoly ((toPoly a * toPoly b) %ₘ gcmPoly) =
      AdjoinRoot.mk gcmPoly (toPoly a * toPoly b) := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div (toPoly a * toPoly b) gcmPoly]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [this, map_mul]

theorem getMsbD_gone (k : ℕ) : gone.getMsbD k = decide (k = 0) := by
  by_cases hk : k = 0
  · subst hk; decide +kernel
  · unfold gone
    rw [BitVec.getMsbD_shiftLeft]
    simp [hk]

theorem φ_gone : φ gone = 1 := by
  unfold φ
  have : toPoly gone = 1 := by
    ext k
    rw [coeff_toPoly, Polynomial.coeff_one, getMsbD_gone]
    by_cases hk : k = 0 <;> simp [hk]
  rw [this, map_one]

theorem φ_gpow (L : Block) (k : ℕ) : φ (gpow L k) = φ L ^ k := by
  induction k with
  | zero => simp [gpow, φ_gone]
  | succ k ih =>
    unfold gpow at ih ⊢
    rw [Function.iterate_succ_apply', φ_gmul, ih, pow_succ, mul_comm]


/-! ## the hash polynomial -/

theorem sum_zipIdx {M : Type*} [AddCommMonoid M] {α : Type*} (l : List α) (f : α × ℕ → M) :
    (l.zipIdx.map f).sum = ∑ i : Fin l.length, f (l[i], (i : ℕ)) := by
  have : l.zipIdx = List.ofFn (fun i : Fin l.length => (l[i], (i : ℕ))) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [this, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The polynomial `∑ φ(X[j]) T^(x-j)` over `K`. -/
noncomputable def Pl (l : List Bits) : K[X] :=
  ∑ i : Fin l.length, C (φ (Block.ofBits l[i])) * Polynomial.X ^ (l.length - (i : ℕ))

theorem φ_foldl (xs : List Block) (a : Block) :
    φ (xs.foldl (· ^^^ ·) a) = φ a + (xs.map φ).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x t ih => rw [List.foldl_cons, ih, φ_xor]; simp [add_assoc]

theorem φ_ghash_sum (L : Block) (l : List Bits) :
    φ ((l.zipIdx.map fun p => gmul (Block.ofBits p.1) (gpow L (l.length - p.2))).foldl
        (· ^^^ ·) 0) = (Pl l).eval (φ L) := by
  rw [φ_foldl, φ_zero, zero_add, List.map_map, Pl, Polynomial.eval_finsetSum]
  have : ((fun p : Bits × ℕ => φ (gmul (Block.ofBits p.1) (gpow L (l.length - p.2)))) ) =
      fun p => φ (Block.ofBits p.1) * φ L ^ (l.length - p.2) := by
    funext p; rw [φ_gmul, φ_gpow]
  have h2 : (List.map (φ ∘ fun p : Bits × ℕ => gmul (Block.ofBits p.1) (gpow L (l.length - p.2))) l.zipIdx) =
      List.map (fun p : Bits × ℕ => φ (Block.ofBits p.1) * φ L ^ (l.length - p.2)) l.zipIdx := by
    apply List.map_congr_left
    intro p _
    exact congrFun this p
  rw [h2, sum_zipIdx]
  apply Finset.sum_congr rfl
  intro i _
  simp


/-! ## the chunks of a nonce -/

theorem ch_getElem (n : ℕ) (hn : 0 < n) : ∀ (i : ℕ) (l : List α) (h : i < (ch n l).length),
    (ch n l)[i] = (l.drop (n * i)).take n := by
  intro i
  induction i with
  | zero =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    simp [ch_eq n hn l hne]
  | succ i ih =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    have h' := h
    simp only [ch_eq n hn l hne, List.length_cons] at h'
    simp only [ch_eq n hn l hne, List.getElem_cons_succ]
    rw [ih _ (by omega), List.drop_drop]
    congr 2
    rw [Nat.mul_succ]; omega

theorem len_le_blockLen (N : Bits) : N.length ≤ 128 * blockLen 128 N := by
  unfold blockLen
  have := Nat.le_ceil ((N.length : ℚ) / 128)
  have h2 : (N.length : ℚ) ≤ 128 * (⌈(N.length : ℚ) / 128⌉₊ : ℚ) := by
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast h2

/-- The padded string of a nonce. -/
def T (N : Bits) : Bits := N ++ zeros (128 * blockLen 128 N - N.length) ++ str 128 N.length

/-- The chunks of a nonce. -/
def Xs (N : Bits) : List Bits := (T N).toChunks 128

theorem length_T (N : Bits) : (T N).length = 128 * (blockLen 128 N + 1) := by
  have := len_le_blockLen N
  simp only [T, List.length_append, zeros, List.length_replicate, length_str]
  omega

theorem Xs_eq (N : Bits) : Xs N = ch 128 (T N) := toChunks_eq 128 (by norm_num) _

theorem Xs_spec (N : Bits) :
    (Xs N).length = blockLen 128 N + 1 ∧ (∀ c ∈ Xs N, c.length = 128) ∧ (Xs N).flatten = T N := by
  rw [Xs_eq]
  exact ch_spec 128 (by norm_num) (blockLen 128 N + 1) (T N) (by rw [length_T])

theorem Xs_getElem (N : Bits) (i : ℕ) (h : i < (Xs N).length) :
    (Xs N)[i] = ((T N).drop (128 * i)).take 128 := by
  have : (Xs N)[i] = (ch 128 (T N))[i]'(by rw [← Xs_eq]; exact h) := by
    congr 1; exact Xs_eq N
  rw [this, ch_getElem 128 (by norm_num)]


/-! ## the root bound -/

theorem φ_ghash (L : Block) (N : Bits) (hN : ValidNonce N) (h96 : N.length ≠ 96) :
    φ (ghash L [] N) = (Pl (Xs N)).eval (φ L) := by
  have h : ghash L [] N = ((Xs N).zipIdx.map fun p => gmul (Block.ofBits p.1)
      (gpow L ((Xs N).length - p.2))).foldl (· ^^^ ·) 0 := IOM.Thm2D.ghash_nil_eq_sum L N hN h96
  rw [h]
  exact φ_ghash_sum L (Xs N)

end IOM.T2D
end

section
namespace IOM.T2D.Count

open Equiv Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem card_fiber1_const (z L L' : α) :
    (univ.filter fun P : Perm α => P z = L).card = (univ.filter fun P : Perm α => P z = L').card := by
  apply Finset.card_bij' (fun P _ => swap L L' * P) (fun P _ => swap L L' * P)
  · intro P hP; simp only [mem_filter, mem_univ, true_and] at hP ⊢
    simp [Perm.mul_apply, hP]
  · intro P hP; simp only [mem_filter, mem_univ, true_and] at hP ⊢
    rw [Perm.mul_apply, hP, swap_apply_right]
  · intro P _; exact swap_mul_self_mul L L' P
  · intro P _; exact swap_mul_self_mul L L' P

theorem card_fiber1 (z L : α) :
    ((univ.filter fun P : Perm α => P z = L).card : ℝ) =
      ((Fintype.card α).factorial : ℝ) / Fintype.card α := by
  have hn : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨z⟩
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Perm α))) (t := univ)
    (f := fun P : Perm α => P z) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_perm] at h
  have h2 : ∑ b : α, (univ.filter fun P : Perm α => P z = b).card =
      ∑ _b : α, (univ.filter fun P : Perm α => P z = L).card :=
    Finset.sum_congr rfl fun b _ => card_fiber1_const z b L
  rw [h2, sum_const, card_univ, smul_eq_mul] at h
  rw [eq_div_iff hn.ne', h]; push_cast; ring

theorem card_fiber2_const (z j L b b' : α) (hb : b ≠ L) (hb' : b' ≠ L) :
    (univ.filter fun P : Perm α => P z = L ∧ P j = b).card =
      (univ.filter fun P : Perm α => P z = L ∧ P j = b').card := by
  apply Finset.card_bij' (fun P _ => swap b b' * P) (fun P _ => swap b b' * P)
  · intro P hP; simp only [mem_filter, mem_univ, true_and] at hP ⊢
    rw [Perm.mul_apply, Perm.mul_apply, hP.1, hP.2, swap_apply_left,
      swap_apply_of_ne_of_ne hb.symm hb'.symm]
    exact ⟨rfl, rfl⟩
  · intro P hP; simp only [mem_filter, mem_univ, true_and] at hP ⊢
    rw [Perm.mul_apply, Perm.mul_apply, hP.1, hP.2, swap_apply_right,
      swap_apply_of_ne_of_ne hb.symm hb'.symm]
    exact ⟨rfl, rfl⟩
  · intro P _; exact swap_mul_self_mul b b' P
  · intro P _; exact swap_mul_self_mul b b' P

theorem card_fiber1_eq_sum (z j L : α) (hj : j ≠ z) :
    (univ.filter fun P : Perm α => P z = L).card =
      ∑ b ∈ univ.erase L, (univ.filter fun P : Perm α => P z = L ∧ P j = b).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun P : Perm α => P j) (t := univ.erase L)]
  · apply Finset.sum_congr rfl; intro b _
    rw [Finset.filter_filter]
  · intro P hP
    have hP : P z = L := (mem_filter.mp hP).2
    simp only [coe_erase, coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
    intro h; rw [← hP] at h; exact hj (P.injective h)

theorem card_fiber2 (z j L b : α) (hj : j ≠ z) (hb : b ≠ L) :
    ((univ.filter fun P : Perm α => P z = L ∧ P j = b).card : ℝ) =
      ((Fintype.card α).factorial : ℝ) / Fintype.card α / (Fintype.card α - 1) := by
  have h := card_fiber1_eq_sum z j L hj
  have h2 : ∑ b' ∈ univ.erase L, (univ.filter fun P : Perm α => P z = L ∧ P j = b').card =
      ∑ _b' ∈ univ.erase L, (univ.filter fun P : Perm α => P z = L ∧ P j = b).card :=
    Finset.sum_congr rfl fun b' hb' => card_fiber2_const z j L b' b (mem_erase.mp hb').1 hb
  rw [h2, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ] at h
  have h3 := card_fiber1 z L
  rw [h] at h3
  have hn1n : 1 < Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨j, z, hj⟩
  have hn1 : (1 : ℝ) < Fintype.card α := by exact_mod_cast hn1n
  have : ((Fintype.card α - 1 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  push_cast at h3
  rw [this] at h3
  rw [eq_div_iff (by linarith), ← h3]; ring

theorem card_fiber2S (z j L : α) (hj : j ≠ z) (S : Finset α) :
    ((univ.filter fun P : Perm α => P z = L ∧ P j ∈ S).card : ℝ) =
      (S.erase L).card * (((Fintype.card α).factorial : ℝ) / Fintype.card α / (Fintype.card α - 1)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun P : Perm α => P j) (t := S.erase L)]
  · push_cast
    rw [show ((S.erase L).card : ℝ) * (((Fintype.card α).factorial : ℝ) / Fintype.card α /
        (Fintype.card α - 1)) = ∑ _b ∈ S.erase L, (((Fintype.card α).factorial : ℝ) /
        Fintype.card α / (Fintype.card α - 1)) by rw [sum_const, nsmul_eq_mul]]
    apply Finset.sum_congr rfl; intro b hb
    rw [Finset.filter_filter, ← card_fiber2 z j L b hj (mem_erase.mp hb).1]
    congr 2; ext P; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ (mem_erase.mp hb).2⟩, h3⟩
  · intro P hP
    have hP : P z = L ∧ P j ∈ S := (mem_filter.mp hP).2
    simp only [mem_coe, mem_erase]
    refine ⟨?_, hP.2⟩
    intro h; rw [← hP.1] at h; exact hj (P.injective h)

/-- The main count: `#{P | P (f (P z)) ∈ S}`. -/
theorem card_main (z : α) (f : α → α) (S : Finset α) :
    ((univ.filter fun P : Perm α => P (f (P z)) ∈ S).card : ℝ) =
      ∑ L : α, (if f L = z then (if L ∈ S then ((Fintype.card α).factorial : ℝ) / Fintype.card α else 0)
        else (S.erase L).card * (((Fintype.card α).factorial : ℝ) / Fintype.card α / (Fintype.card α - 1))) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun P : Perm α => P z) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  apply Finset.sum_congr rfl; intro L _
  rw [Finset.filter_filter]
  split_ifs with h1 h2
  · rw [← card_fiber1 z L]; congr 2; ext P; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; subst h; exact ⟨by rw [h1]; exact h2, rfl⟩
  · norm_cast; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro P - ⟨h4, h3⟩; subst h3; rw [h1] at h4; exact h2 h4
  · rw [← card_fiber2S z (f L) L h1 S]; congr 2; ext P; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h4, h3⟩; subst h3; exact ⟨rfl, h4⟩
    · rintro ⟨h3, h4⟩; subst h3; exact ⟨h4, rfl⟩

end IOM.T2D.Count
end

section
set_option maxRecDepth 100000

namespace IOM.T2D

open IOM Polynomial Finset

/-! ## the field side: a nonce whose GHASH vanishes exactly at `0`, `1`, `2` -/

theorem φ_surj (k : K) : ∃ b : Block, φ b = k := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective k
  refine ⟨ofPoly (f %ₘ gcmPoly), ?_⟩
  have hd : (f %ₘ gcmPoly).degree < 128 := by
    have := Polynomial.degree_modByMonic_lt f gcmPoly_monic
    rwa [gcmPoly_degree] at this
  unfold φ
  rw [toPoly_ofPoly _ hd]
  conv_rhs => rw [← Polynomial.modByMonic_add_div f gcmPoly]
  rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- The two nonzero roots, as blocks. -/
def a1 : Block := 1#128
def a2 : Block := 2#128

/-- The length block `str_128(256)` of a 256-bit nonce. -/
def lenBlk : Block := Block.ofBits (str 128 256)

theorem lenBlk_eq : lenBlk = 256#128 := by
  unfold lenBlk Block.ofBits
  rw [int_str]; decide

noncomputable def cL : K := φ lenBlk
noncomputable def α1 : K := φ a1
noncomputable def α2 : K := φ a2
noncomputable def x1 : K := cL / (α1 * α2)
noncomputable def x2 : K := -(x1 * (α1 + α2))

noncomputable def b1 : Block := Classical.choose (φ_surj x1)
noncomputable def b2 : Block := Classical.choose (φ_surj x2)

theorem φ_b1 : φ b1 = x1 := Classical.choose_spec (φ_surj x1)
theorem φ_b2 : φ b2 = x2 := Classical.choose_spec (φ_surj x2)

/-- The forging nonce `N' = X₁ ‖ X₂`, 256 bits. -/
noncomputable def N' : Bits := b1.toBits ++ b2.toBits

theorem length_N' : N'.length = 256 := by
  simp [N', length_toBits]

theorem blockLen_N' : blockLen 128 N' = 2 := by
  unfold blockLen; rw [length_N']; norm_num

theorem T_N' : T N' = b1.toBits ++ b2.toBits ++ str 128 256 := by
  unfold T; rw [blockLen_N', length_N']; simp [N', zeros]

theorem Xs_N' : Xs N' = [b1.toBits, b2.toBits, str 128 256] := by
  have hl : (Xs N').length = 3 := by rw [(Xs_spec N').1, blockLen_N']
  apply List.ext_getElem (by rw [hl]; rfl)
  intro i h1 h2
  rw [Xs_getElem, T_N']
  have e1 := length_toBits b1
  have e2 := length_toBits b2
  have e3 := length_str 128 256
  rw [hl] at h1
  interval_cases i
  · simp [List.take_append_of_le_length, e1]
  · simp [List.drop_append, e1, e2, List.take_append_of_le_length]
  · rw [List.drop_append, List.drop_append, List.drop_eq_nil_of_le (by omega),
      List.drop_eq_nil_of_le (by omega)]
    simp [e1, e2, List.take_of_length_le, e3]

theorem validNonce_N' : ValidNonce N' := by
  unfold ValidNonce; rw [length_N']; norm_num

theorem φ_J (L : Block) :
    φ (ghash L [] N') = x1 * φ L ^ 3 + x2 * φ L ^ 2 + cL * φ L := by
  rw [φ_ghash L N' validNonce_N' (by rw [length_N']; norm_num), Xs_N']
  unfold Pl
  simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ, Fin.sum_univ_zero, eval_add,
    eval_mul, eval_C, eval_X_pow, eval_finsetSum]
  simp [ofBits_toBits, φ_b1, φ_b2, cL, lenBlk]
  ring

theorem a_ne : a1 ≠ 0 ∧ a2 ≠ 0 ∧ a1 ≠ a2 ∧ lenBlk ≠ 0 := by
  rw [lenBlk_eq]; unfold a1 a2; decide

theorem φ_J_eq_zero (L : Block) : ghash L [] N' = 0 ↔ L = 0 ∨ L = a1 ∨ L = a2 := by
  obtain ⟨h1, h2, h12, hc⟩ := a_ne
  have hα1 : α1 ≠ 0 := φ_ne_zero _ h1
  have hα2 : α2 ≠ 0 := φ_ne_zero _ h2
  have hc' : cL ≠ 0 := φ_ne_zero _ hc
  have hx1 : x1 ≠ 0 := div_ne_zero hc' (mul_ne_zero hα1 hα2)
  have hfac : ∀ t : K, x1 * t ^ 3 + x2 * t ^ 2 + cL * t = x1 * (t * ((t - α1) * (t - α2))) := by
    intro t
    have : cL = x1 * (α1 * α2) := by unfold x1; field_simp
    rw [this]; unfold x2; ring
  constructor
  · intro h
    have h0 := congrArg φ h
    rw [φ_J, φ_zero, hfac] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hx1
    rcases mul_eq_zero.mp h with h | h
    · left; exact φ_inj _ _ (by rw [h, φ_zero])
    rcases mul_eq_zero.mp h with h | h
    · right; left; exact φ_inj _ _ (sub_eq_zero.mp h)
    · right; right; exact φ_inj _ _ (sub_eq_zero.mp h)
  · intro h
    apply φ_inj
    rw [φ_J, φ_zero, hfac]
    rcases h with rfl | rfl | rfl
    · rw [φ_zero]; ring
    · show x1 * (α1 * ((α1 - α1) * (α1 - α2))) = 0; ring
    · show x1 * (α2 * ((α2 - α1) * (α2 - α2))) = 0; ring

/-! ## GCM-𝒟 on the forging query -/

theorem ghash_nil_nil (L : Block) : ghash L [] [] = 0 := by
  have hb : blockLen 128 ([] : Bits) = 0 := by simp [blockLen]
  unfold ghash
  simp only [hb, List.length_nil, mul_zero, Nat.sub_zero, zeros, List.replicate_zero,
    List.nil_append, List.append_nil]
  have hl : (str 64 0 ++ str 64 0).length = 128 := by simp [length_str]
  rw [toChunks_eq 128 (by norm_num), ch_eq 128 (by norm_num) _ (by intro h; rw [h] at hl; simp at hl),
    List.drop_of_length_le (by rw [hl]), ch_nil, List.take_of_length_le (by rw [hl])]
  simp only [List.foldl_cons, List.foldl_nil]
  have h0 : Block.ofBits (str 64 0 ++ str 64 0) = 0 := by
    unfold Block.ofBits; rw [show str 64 0 ++ str 64 0 = str 128 0 by decide, int_str]; rfl
  rw [h0]
  apply φ_inj
  rw [φ_gmul, φ_xor, φ_zero]; ring

/-- The tag-check set: blocks whose 64 leftmost bits are zero. -/
noncomputable def Sset : Finset Block := univ.filter fun b => msb 64 b.toBits = zeros 64

theorem forge_iff (P : Equiv.Perm Block) :
    (gcmDec 64 P N' [] [] (zeros 64)).isSome = true ↔ P (ghash (P 0) [] N') ∈ Sset := by
  have hdom : (1 ≤ N'.length ∧ N'.length ≤ 2 ^ 64 - 1 ∧ ([] : Bits).length ≤ 2 ^ 64 - 1 ∧
      ([] : Bits).length ≤ 128 * (2 ^ 32 - 2)) := by rw [length_N']; norm_num
  have hic : initCounter (P 0) N' = ghash (P 0) [] N' := by
    unfold initCounter; rw [if_neg (by rw [length_N']; norm_num)]
  unfold gcmDec
  rw [if_neg (not_not.mpr hdom)]
  have hx : ∀ x : Block, x ^^^ 0 = x := fun x => by simp
  simp only [hic, ghash_nil_nil, hx, Sset, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_contra h'
    rw [if_pos (Ne.symm h')] at h
    simp at h
  · intro h
    rw [if_neg (by rw [h]; exact fun e => e rfl)]
    simp

theorem mem_Sset_of_lt (b : Block) (hb : b.toNat < 2 ^ 64) : b ∈ Sset := by
  rw [Sset, mem_filter]; refine ⟨mem_univ _, ?_⟩
  simp only [msb, Block.toBits, zeros]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_replicate] at h2
  simp only [List.getElem_take, List.getElem_ofFn, List.getElem_replicate]
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [BitVec.getLsbD, show i < 128 by omega, decide_true, Bool.true_and]
  apply Nat.testBit_lt_two_pow
  calc b.toNat < 2 ^ 64 := hb
    _ ≤ 2 ^ (128 - 1 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem card_Sset : 2 ^ 64 ≤ Sset.card := by
  have : (Finset.range (2 ^ 64)).card ≤ Sset.card := by
    apply Finset.card_le_card_of_injOn (fun k => BitVec.ofNat 128 k)
    · intro k hk
      apply mem_Sset_of_lt
      simp only [coe_range, Set.mem_Iio] at hk
      rw [BitVec.toNat_ofNat]; omega
    · intro k hk k' hk' e
      simp only [coe_range, Set.mem_Iio] at hk hk'
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega
  simpa using this

theorem R_sub : (0 : Block) ∈ Sset ∧ a1 ∈ Sset ∧ a2 ∈ Sset :=
  ⟨mem_Sset_of_lt _ (by decide), mem_Sset_of_lt _ (by decide), mem_Sset_of_lt _ (by decide)⟩

/-! ## the probability -/

/-- The forging adversary: one decryption query `(N', ε, ε, 0^64)`. -/
noncomputable def forger : AuthAdv := .query (.inr (N', [], [], zeros 64)) fun _ => .ret false

theorem resources : AuthResources 64 0 1 0 2 0 forger := by
  intro P
  simp only [forger, OracleAdv.AllPathsDet, List.nil_append, AuthTranscriptOk]
  have hb : blockLen 128 ([] : Bits) = 0 := by simp [blockLen]
  have hz : (zeros 64).length = 64 := by simp [zeros]
  simp [List.filterMap_cons, blockLen_N', hb, hz]

theorem card_filter_iff {β : Type} [Fintype β] {p q : β → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ q x) : (univ.filter p).card = (univ.filter q).card := by
  apply congrArg Finset.card; ext x; simp only [mem_filter, mem_univ, true_and, h]

theorem adv_eq : advAuth 64 randPerm forger =
    ((univ.filter fun P : Equiv.Perm Block => P (ghash (P 0) [] N') ∈ Sset).card : ℝ) /
      (Fintype.card Block).factorial := by
  have hrun : ∀ E : Block → Block, forger.runState (authOracle 64 E) ⟨[], false⟩ =
      PMF.pure (false, ⟨[], (gcmDec 64 E N' [] [] (zeros 64)).isSome⟩) := by
    intro E
    simp [forger, OracleAdv.runState, authOracle]
  unfold advAuth randPerm
  have hb : ∀ {α β : Type} (p : PMF α) (g : α → β), (p.bind fun a => PMF.pure (g a)) = p.map g :=
    fun p g => PMF.bind_pure_comp g p
  simp only [hrun]
  rw [hb, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  simp only [Set.preimage, Function.comp, Set.mem_setOf_eq, forge_iff]
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_perm]
  rw [Fintype.card_ofFinset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_filter_iff (p := Membership.mem {x : Equiv.Perm Block | x (ghash (x 0) [] N') ∈ Sset}) (q := fun P : Equiv.Perm Block => P (ghash (P 0) [] N') ∈ Sset) (fun P => Iff.rfl)]

theorem hcard : Fintype.card Block = 2 ^ 128 :=
  (FinEnum.card_eq_fintypeCard).symm.trans (FinEnum.card_bitVec 128)

theorem R_eq : (univ.filter fun L : Block => ghash L [] N' = 0) = {0, a1, a2} := by
  ext L; simp only [mem_filter, mem_univ, true_and, φ_J_eq_zero, mem_insert, mem_singleton]

theorem R_card : ({0, a1, a2} : Finset Block).card = 3 := by
  obtain ⟨h1, h2, h12, -⟩ := a_ne
  rw [card_insert_of_notMem, card_pair h12]
  simp only [mem_insert, mem_singleton, not_or]
  exact ⟨Ne.symm h1, Ne.symm h2⟩

theorem sum_erase_card (T S : Finset Block) :
    ∑ L ∈ T, (S.erase L).card + (T.filter (· ∈ S)).card = T.card * S.card := by
  rw [card_filter, ← sum_add_distrib]
  rw [show T.card * S.card = ∑ _L ∈ T, S.card by rw [sum_const, smul_eq_mul]]
  apply sum_congr rfl; intro L _
  rw [card_erase_eq_ite]
  split_ifs with h
  · have : 0 < S.card := card_pos.mpr ⟨L, h⟩
    omega
  · simp

theorem card_forge :
    ((univ.filter fun P : Equiv.Perm Block => P (ghash (P 0) [] N') ∈ Sset).card : ℝ) =
      ((Fintype.card Block).factorial : ℝ) / Fintype.card Block *
        (3 + ((Fintype.card Block - 4) * Sset.card + 3) / (Fintype.card Block - 1)) := by
  rw [Count.card_main 0 (fun L => ghash L [] N') Sset, Finset.sum_ite, R_eq, filter_not, R_eq]
  obtain ⟨h0, h1, h2⟩ := R_sub
  have hRS : ({0, a1, a2} : Finset Block) ⊆ Sset := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have e1 : ∑ L ∈ ({0, a1, a2} : Finset Block),
      (if L ∈ Sset then ((Fintype.card Block).factorial : ℝ) / Fintype.card Block else 0) =
      3 * (((Fintype.card Block).factorial : ℝ) / Fintype.card Block) := by
    rw [sum_congr rfl (fun L hL => if_pos (hRS hL)), sum_const, R_card, nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, ← sum_mul]
  have hs := sum_erase_card (univ \ {0, a1, a2}) Sset
  have hf : (univ \ {0, a1, a2}).filter (· ∈ Sset) = Sset \ {0, a1, a2} := by
    ext x; rw [mem_filter, mem_sdiff, mem_sdiff]
    exact ⟨fun ⟨⟨_, h⟩, h'⟩ => ⟨h', h⟩, fun ⟨h', h⟩ => ⟨⟨mem_univ _, h⟩, h'⟩⟩
  rw [hf] at hs
  have hc1 := card_sdiff_add_card_eq_card hRS
  have hc2 := card_sdiff_add_card_eq_card (subset_univ ({0, a1, a2} : Finset Block))
  rw [R_card] at hc1
  rw [R_card, card_univ] at hc2
  have hn : (4 : ℕ) ≤ Fintype.card Block := by rw [hcard]; norm_num
  have hsum : (∑ L ∈ univ \ {0, a1, a2}, ((Sset.erase L).card : ℝ)) =
      (Fintype.card Block - 4) * Sset.card + 3 := by
    have : (∑ L ∈ univ \ {0, a1, a2}, ((Sset.erase L).card : ℝ)) +
        ((Sset \ {0, a1, a2}).card : ℝ) = ((univ \ {0, a1, a2}).card : ℝ) * Sset.card := by
      exact_mod_cast hs
    have e3 : ((Sset \ {0, a1, a2}).card : ℝ) = Sset.card - 3 := by
      have : ((Sset \ {0, a1, a2}).card : ℝ) + 3 = Sset.card := by exact_mod_cast hc1
      linarith
    have e4 : ((univ \ {0, a1, a2}).card : ℝ) = Fintype.card Block - 3 := by
      have : ((univ \ {0, a1, a2} : Finset Block).card : ℝ) + 3 = Fintype.card Block := by exact_mod_cast hc2
      linarith
    rw [e3, e4] at this
    linarith
  rw [hsum]
  have hn1 : (Fintype.card Block : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ Fintype.card Block := by exact_mod_cast hn
    linarith
  ring

theorem bound_false (k : ℝ) (hk : 2 ^ 64 ≤ k) (n : ℝ) (hn : n = 2 ^ 128) :
    ¬ ((1 / n) * (3 + ((n - 4) * k + 3) / (n - 1)) ≤
      0.5 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ 2 / 2 ^ 128 +
        2 ^ 22 * (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) * (((2 : ℕ) : ℝ) + 1) / 2 ^ 128 +
          ((1 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1) / 2 ^ 64) := by
  subst hn
  intro h
  have hn1 : (0 : ℝ) < 2 ^ 128 - 1 := by norm_num
  have key : (1 / (2 : ℝ) ^ 128) * (3 + ((2 ^ 128 - 4) * k + 3) / (2 ^ 128 - 1)) ≥
      (1 / (2 : ℝ) ^ 128) * (3 + ((2 ^ 128 - 4) * 2 ^ 64 + 3) / (2 ^ 128 - 1)) := by
    gcongr
  norm_num at h key
  linarith

theorem disproof : ¬ (∀ (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A),
    advAuth τ randPerm A ≤
      0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 + 2 ^ 22 * (q + q' + 1) * (σ + q) * (ℓN + 1) / 2 ^ 128 +
        q' * (ℓA + 1) / 2 ^ τ) := by
  intro h
  have h1 := h 64 ⟨le_refl _, by norm_num⟩ 0 1 0 2 0 forger resources
  rw [adv_eq, card_forge] at h1
  have hn : (Fintype.card Block : ℝ) = 2 ^ 128 := by rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  have hk : (2 : ℝ) ^ 64 ≤ Sset.card := by exact_mod_cast card_Sset
  apply bound_false (Sset.card) hk (Fintype.card Block) hn
  have hf : ((Fintype.card Block).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have e : ((Fintype.card Block).factorial : ℝ) / Fintype.card Block *
      (3 + ((Fintype.card Block - 4) * Sset.card + 3) / (Fintype.card Block - 1)) /
        (Fintype.card Block).factorial =
      1 / Fintype.card Block * (3 + ((Fintype.card Block - 4) * Sset.card + 3) / (Fintype.card Block - 1)) := by
    rw [div_eq_iff hf]; ring
  rw [e] at h1
  exact_mod_cast h1

end IOM.T2D
end

open IOM in
theorem solution : ¬ (∀ (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q q' σ ℓN ℓA : ℕ) (A : AuthAdv)
    (hA : AuthResources τ q q' σ ℓN ℓA A),
    advAuth τ randPerm A ≤
      0.5 * (σ + q + q' + 1) ^ 2 / 2 ^ 128 + 2 ^ 22 * (q + q' + 1) * (σ + q) * (ℓN + 1) / 2 ^ 128 +
        q' * (ℓA + 1) / 2 ^ τ) :=
  IOM.T2D.disproof
