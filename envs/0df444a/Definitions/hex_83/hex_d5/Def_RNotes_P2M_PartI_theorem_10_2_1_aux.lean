-- Prove2me | Definitions.hex_83.hex_d5.Def_RNotes_P2M_PartI_theorem_10_2_1_aux
-- name    : RNotes_P2M_PartI_theorem_10_2_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:17:55.852568+00:00
-- url     : https://prove2.me/theorems/83d535a1-ab19-5714-ae41-8b4f525dc0f6
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_10_2_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_10_2_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 51 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_10_2_1_aux of the rnote repository at 2f29395f.

import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian
import Definitions.hex_b5.hex_85.Def_RamanujanLostNotebook_PartI_ch10_ch10W
import Definitions.hex_90.hex_3f.Def_RamanujanLostNotebook_PartI_ch10_ch10U
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for the Chapter 10 finite Rogers--Ramanujan cluster

Shared kernel identities for `theorem_10_2_1_a`, `theorem_10_2_1_b` and `equation_10_2_6`.
No `# Prove2Me node` header: this is a helper file.

Notation follows `.goedel/route-ch10.md`:
`P k = (q;q)_k`, `gd n d = [n;d] - [n;d-1]`, `What c m`, `Lsum c m`, `Hyp K`,
and the Gosper certificates `Gs`, `Gb`, `Gu`.
-/

open scoped BigOperators
namespace RamanujanLostNotebook.PartI

noncomputable section

/-- `(q;q)_k`, the finite q-Pochhammer symbol with base q. -/
def ch10P (q : ℂ) (k : ℕ) : ℂ := qPoch q q k

/-- `gd n d = [n;d] - [n;d-1]`, the Gaussian difference (signed lower index). -/
def ch10gd (q : ℂ) (n d : ℕ) : ℂ :=
  ch10Gaussian q n (d : ℤ) - ch10Gaussian q n ((d : ℤ) - 1)

/-- The kernel sum `What c m = Σ_{d=0}^m q^{(2m+c+1-d)d} gd (2m+c) d`. -/
def ch10What (q : ℂ) (c m : ℕ) : ℂ :=
  ∑ d ∈ Finset.range (m + 1),
    q ^ ((2 * m + c + 1 - d) * d) * ch10gd q (2 * m + c) d

/-- The left side of the kernel identity (K★). -/
def ch10Lsum (q : ℂ) (c m : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (m + 1), q ^ (i ^ 2 + c * i) / (ch10P q i * ch10P q (c + i))

/-- The bounded nonvanishing hypothesis. -/
def ch10Hyp (q : ℂ) (K : ℕ) : Prop := ∀ k ≤ K, ch10P q k ≠ 0

/-- The Gosper certificate for (K★), level step m → m+1. -/
def ch10Gs (q : ℂ) (c m d : ℕ) : ℂ :=
  q ^ ((2 * m + c + 1 - d) * d) * (1 - q ^ d) *
    (q ^ (2 * d) + q ^ d - q ^ (2 * m + c + 3)) /
      (ch10P q d * ch10P q (2 * m + c + 3 - d))

/-- The Bailey-kernel summand. -/
def ch10sB (q : ℂ) (c m i : ℕ) : ℂ :=
  q ^ (i ^ 2 + c * i) / (ch10P q i * ch10P q (m - i) * ch10P q (c + i))

/-- The Bailey-kernel certificate. -/
def ch10Gb (q : ℂ) (c m i : ℕ) : ℂ :=
  -q ^ (m - i) * (1 - q ^ i) * (1 - q ^ (c + i)) * ch10sB q c m i

/-- The unit-pair sequence at a = 1. -/
def ch10au (q : ℂ) (r : ℕ) : ℂ :=
  if r = 0 then 1 else (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * (1 + q ^ r)

/-- The unit-pair certificate. -/
def ch10Gu (q : ℂ) (n r : ℕ) : ℂ :=
  (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) / (ch10P q (n - r) * ch10P q (n + r - 1))

/-! ## Basic product identities -/

/-- `P (k+1) = P k * (1 - q^(k+1))`. -/
lemma ch10P_succ (q : ℂ) (k : ℕ) :
    ch10P q (k + 1) = ch10P q k * (1 - q ^ (k + 1)) := by
  simp only [ch10P, qPoch]
  rw [Finset.prod_range_succ, pow_succ]
  ring

/-- `qPoch a q (m+k) = qPoch a q m * qPoch (a*q^m) q k`. -/
lemma ch10_qPoch_add (a q : ℂ) (m k : ℕ) :
    qPoch a q (m + k) = qPoch a q m * qPoch (a * q ^ m) q k := by
  simp only [qPoch]
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  rw [pow_add]
  ring

/-- Corollary: `P (2*N) = P N * qPoch (q^(N+1)) q N`. -/
lemma ch10P_two_mul (q : ℂ) (N : ℕ) :
    ch10P q (2 * N) = ch10P q N * qPoch (q ^ (N + 1)) q N := by
  have h := ch10_qPoch_add q q N N
  rw [show N + N = 2 * N by omega] at h
  simp only [ch10P]
  rw [h]
  congr 1
  rw [pow_succ']

/-- Corollary: `(1 - q) * qPoch (q^2) q k = P (k+1)`. -/
lemma ch10P_one_sub (q : ℂ) (k : ℕ) :
    (1 - q) * qPoch (q ^ 2) q k = ch10P q (k + 1) := by
  induction k with
  | zero => simp [ch10P, qPoch]
  | succ k ih =>
    have hp : qPoch (q^2) q (k+1) = qPoch (q^2) q k * (1 - q^2 * q^k) := by
      simp only [qPoch]
      rw [Finset.prod_range_succ]
    rw [hp, ch10P_succ]
    rw [← ih]
    have hexp : q ^ (k + 1 + 1) = q^2 * q^k := by
      rw [show k + 1 + 1 = 2 + k by omega, pow_add]
    rw [hexp]
    ring

/-- Nonvanishing from a bounded hypothesis. -/
lemma ch10Hyp_of_powers (q : ℂ) (K : ℕ) (h : ∀ k, 0 < k → k ≤ K → q ^ k ≠ 1) :
    ch10Hyp q K := by
  intro k hk
  unfold ch10P qPoch
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi1 : 0 < i + 1 := by omega
  have hik : i + 1 ≤ k := by
    have := Finset.mem_range.mp hi
    omega
  have hkK : k ≤ K := hk
  have hq : q ^ (i + 1) ≠ 1 := h (i + 1) hi1 (le_trans hik hkK)
  intro hzero
  apply hq
  have hq1 : q * q ^ i = 1 := by linear_combination -hzero
  rwa [← pow_succ'] at hq1

/-- A nonzero factor from a bounded hypothesis. -/
lemma ch10_one_sub_ne (q : ℂ) {K k : ℕ} (hH : ch10Hyp q K) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    1 - q ^ k ≠ 0 := by
  intro h
  have hq : q ^ k = 1 := by linear_combination -h
  have hp : qPoch q q k ≠ 0 := hH k hkK
  unfold ch10P qPoch at hp
  rw [Finset.prod_ne_zero_iff] at hp
  have hmem : k - 1 ∈ Finset.range k := by
    rw [Finset.mem_range]; omega
  refine hp (k - 1) hmem ?_
  have hk : k = (k - 1) + 1 := by omega
  have hq' : q * q ^ (k - 1) = 1 := by
    rw [← pow_succ', ← hk]
    exact hq
  linear_combination -hq'

/-! ## Gaussian coefficients -/

/-- `ch10Gaussian q n d` at a natural lower index `d ≤ n`. -/
lemma ch10Gaussian_nat (q : ℂ) {n d : ℕ} (hd : d ≤ n) :
    ch10Gaussian q n (d : ℤ) = ch10P q n / (ch10P q d * ch10P q (n - d)) := by
  simp only [ch10Gaussian, ch10P, Int.toNat_natCast]
  have h : (0:ℤ) ≤ (d:ℤ) ∧ (d:ℤ) ≤ (n:ℤ) := by omega
  rw [if_pos h]
  have hnd : ((n:ℤ) - (d:ℤ)).toNat = n - d := by omega
  rw [hnd]

/-- `ch10Gaussian q n (d-1)` at a natural lower index `1 ≤ d ≤ n`. -/
lemma ch10Gaussian_nat_pred (q : ℂ) {n d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ n) :
    ch10Gaussian q n ((d : ℤ) - 1) =
      ch10P q n / (ch10P q (d - 1) * ch10P q (n - (d - 1))) := by
  simp only [ch10Gaussian, ch10P]
  have h : (0:ℤ) ≤ (d:ℤ) - 1 ∧ (d:ℤ) - 1 ≤ (n:ℤ) := by omega
  rw [if_pos h]
  have h1 : ((d:ℤ) - 1).toNat = d - 1 := by omega
  have h2 : ((n:ℤ) - ((d:ℤ) - 1)).toNat = n - (d - 1) := by omega
  rw [h1, h2]

/-- The cleared Gaussian-difference identity (S1). -/
lemma ch10_gd_cleared (q : ℂ) {n d : ℕ} (hH : ch10Hyp q n) (hd : d ≤ n) :
    ch10gd q n d * ch10P q d * ch10P q (n + 1 - d) =
      ch10P q n * (q ^ d - q ^ (n + 1 - d)) := by
  rcases d with _ | e
  · have hPn : qPoch q q n ≠ 0 := hH n le_rfl
    have hQ0 : qPoch q q 0 = 1 := by simp [qPoch]
    have hP0 : ch10P q 0 = 1 := hQ0
    have hg : ch10gd q n 0 = 1 := by
      simp only [ch10gd, ch10Gaussian, Nat.cast_zero]
      have h1 : (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ (n:ℤ) := by omega
      have h2 : ¬ ((0:ℤ) ≤ 0 - 1 ∧ (0:ℤ) - 1 ≤ (n:ℤ)) := by omega
      rw [if_pos h1, if_neg h2]
      have ht0 : (0:ℤ).toNat = 0 := rfl
      have htn : ((n:ℤ) - 0).toNat = n := by omega
      rw [ht0, htn, hQ0, one_mul, sub_zero, div_self hPn]
    rw [hg, hP0, show n + 1 - 0 = n + 1 by omega, ch10P_succ q n, pow_zero]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = e + 1 + m := ⟨n - (e + 1), by omega⟩
    have hle : e + 1 ≤ e + 1 + m := Nat.le_add_right _ _
    have h1 : ch10Gaussian q (e + 1 + m) ((e + 1 : ℕ) : ℤ) =
        ch10P q (e + 1 + m) / (ch10P q (e + 1) * ch10P q m) := by
      rw [ch10Gaussian_nat q hle, show e + 1 + m - (e + 1) = m by omega]
    have h2 : ch10Gaussian q (e + 1 + m) (((e + 1 : ℕ) : ℤ) - 1) =
        ch10P q (e + 1 + m) / (ch10P q e * ch10P q (m + 1)) := by
      rw [ch10Gaussian_nat_pred q (by omega) hle, show e + 1 - 1 = e by omega,
        show e + 1 + m - e = m + 1 by omega]
    have hPn : ch10P q (e + 1 + m) ≠ 0 := hH _ le_rfl
    have hPe : ch10P q e ≠ 0 := hH e (by omega)
    have hPm : ch10P q m ≠ 0 := hH m (by omega)
    have hqe : 1 - q ^ (e + 1) ≠ 0 :=
      ch10_one_sub_ne q hH (by omega) (by omega : e + 1 ≤ e + 1 + m)
    have hqm : 1 - q ^ (m + 1) ≠ 0 :=
      ch10_one_sub_ne q hH (by omega) (by omega : m + 1 ≤ e + 1 + m)
    have hsub : e + 1 + m + 1 - (e + 1) = m + 1 := by omega
    unfold ch10gd
    rw [h1, h2, hsub, ch10P_succ q e, ch10P_succ q m]
    field_simp
    ring

/-- Monotonicity of the bounded hypothesis. -/
lemma ch10Hyp_mono {q : ℂ} {K K' : ℕ} (h : K ≤ K') (hH : ch10Hyp q K') : ch10Hyp q K :=
  fun k hk => hH k (le_trans hk h)

/-- The triangle swap for double sums. -/
lemma ch10_triangle_swap (F : ℕ → ℕ → ℂ) (M : ℕ) :
    (∑ n ∈ Finset.range (M+1), ∑ r ∈ Finset.range (n+1), F n r) =
      ∑ r ∈ Finset.range (M+1), ∑ i ∈ Finset.range (M - r + 1), F (r+i) r := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hR : (∑ r ∈ Finset.range (M + 1 + 1),
          ∑ i ∈ Finset.range (M + 1 - r + 1), F (r + i) r)
        = (∑ r ∈ Finset.range (M + 1),
            ∑ i ∈ Finset.range (M - r + 1), F (r + i) r)
          + (∑ r ∈ Finset.range (M + 1), F (M + 1) r) + F (M + 1) (M + 1) := by
      rw [Finset.sum_range_succ]
      rw [show M + 1 - (M + 1) + 1 = 1 by omega, Finset.sum_range_one]
      simp only [Nat.add_zero]
      congr 1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hrM : r ≤ M := by
        have := Finset.mem_range.mp hr
        omega
      rw [show M + 1 - r + 1 = (M - r + 1) + 1 by omega, Finset.sum_range_succ]
      congr 1
      rw [← Nat.add_assoc, Nat.add_sub_of_le hrM]
    rw [Finset.sum_range_succ (fun n => ∑ r ∈ Finset.range (n + 1), F n r) (M + 1), ih, hR,
      Finset.sum_range_succ (fun r => F (M + 1) r) (M + 1)]
    ring

/-! ## K1: the `tau` forms of the two level summands -/

/-- `gd n 0 = 1` under a bounded nonvanishing hypothesis. -/
lemma ch10_gd_zero (q : ℂ) {n : ℕ} (hH : ch10Hyp q n) : ch10gd q n 0 = 1 := by
  have hPn : qPoch q q n ≠ 0 := hH n le_rfl
  have hQ0 : qPoch q q 0 = 1 := by simp [qPoch]
  simp only [ch10gd, ch10Gaussian, Nat.cast_zero]
  have h1 : (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ (n:ℤ) := by omega
  have h2 : ¬ ((0:ℤ) ≤ 0 - 1 ∧ (0:ℤ) - 1 ≤ (n:ℤ)) := by omega
  rw [if_pos h1, if_neg h2]
  have ht0 : (0:ℤ).toNat = 0 := rfl
  have htn : ((n:ℤ) - 0).toNat = n := by omega
  rw [ht0, htn, hQ0, one_mul, sub_zero, div_self hPn]

/-- K1(i): the level-`m` summand in `tau` form, for `d ≤ m`. -/
lemma ch10_omega0_tau (q : ℂ) {c m d : ℕ} (hH : ch10Hyp q (2*m+c+2)) (hd : d ≤ m) :
    q ^ ((2*m+c+1-d)*d) * ch10gd q (2*m+c) d / ch10P q (2*m+c) =
      q ^ ((2*m+c+1-d)*d) * (q^d - q^(2*m+c+1-d)) /
        (ch10P q d * ch10P q (2*m+c+1-d)) := by
  have hcleared := ch10_gd_cleared (q := q) (n := 2*m+c) (d := d)
    (hH := ch10Hyp_mono (by omega) hH) (hd := by omega)
  have hPn : ch10P q (2*m+c) ≠ 0 := hH (2*m+c) (by omega)
  have hPd : ch10P q d ≠ 0 := hH d (by omega)
  have hPd' : ch10P q (2*m+c+1-d) ≠ 0 := hH (2*m+c+1-d) (by omega)
  field_simp [hPn, hPd, hPd']
  linear_combination (q ^ ((2*m+c+1-d)*d)) * hcleared

/-- K1(ii): the level-`m+1` summand in `tau` form, for `1 ≤ d ≤ m+1`. -/
lemma ch10_omega1_tau (q : ℂ) {c m d : ℕ} (hH : ch10Hyp q (2*m+c+2))
    (hd1 : 1 ≤ d) (hd : d ≤ m+1) :
    q ^ ((2*m+c+3-d)*d) * ch10gd q (2*m+c+2) d / ch10P q (2*m+c+2) =
      q ^ ((2*m+c+3-d)*d) * (q^d - q^(2*m+c+3-d)) /
        (ch10P q d * ch10P q (2*m+c+3-d)) := by
  have hcleared := ch10_gd_cleared (q := q) (n := 2*m+c+2) (d := d) (hH := hH) (hd := by omega)
  have hPn : ch10P q (2*m+c+2) ≠ 0 := hH (2*m+c+2) le_rfl
  have hPd : ch10P q d ≠ 0 := hH d (by omega)
  have hPd' : ch10P q (2*m+c+3-d) ≠ 0 := hH (2*m+c+3-d) (by omega)
  field_simp [hPn, hPd, hPd']
  linear_combination (q ^ ((2*m+c+3-d)*d)) * hcleared

/-- K1(iii): the two `d = 0` values. -/
lemma ch10_omega0_zero (q : ℂ) {c m : ℕ} (hH : ch10Hyp q (2*m+c)) :
    q ^ ((2*m+c+1-0)*0) * ch10gd q (2*m+c) 0 / ch10P q (2*m+c) =
      1 / ch10P q (2*m+c) := by
  rw [ch10_gd_zero q hH]
  simp

lemma ch10_omega1_zero (q : ℂ) {c m : ℕ} (hH : ch10Hyp q (2*m+c+2)) :
    q ^ ((2*m+c+3-0)*0) * ch10gd q (2*m+c+2) 0 / ch10P q (2*m+c+2) =
      1 / ch10P q (2*m+c+2) := by
  rw [ch10_gd_zero q hH]
  simp

/-! ## K2: the polynomial kernels -/

/-- Kernel `KS` of (K★). -/
lemma ch10_kernel_S (q x y C : ℂ) :
    x^3*(x - q^3*x*y^2*C) - x*(x - q*x*y^2*C)*(1 - q^2*x*y^2*C)*(1 - q^3*x*y^2*C)
      = x*y^2*C*(q^2*x^2 + q*x - q^3*x^2*y^2*C)*(1 - q^3*x*y^2*C)
        - x*(1 - x)*(x^2 + x - q^3*x^2*y^2*C) := by
  ring

/-- Kernel `KS0` of (K★) at `d = 0`. -/
lemma ch10_kernel_S0 (q P : ℂ) :
    1 - (1 - q*P)*(1 - q^2*P) = P*(q + q^2 - q^3*P) := by
  ring

/-- Kernel `KSB` of (K★) at the boundary. -/
lemma ch10_kernel_SB (q X C : ℂ) :
    X^2*(X - q*X*C) + (1 - X)*(X^2 + X - q*X^2*C) = X*(1 - q*X*C) := by
  ring

/-! ## K3: the Gosper pointwise identity -/

/-- Power-sum helper (3 factors). -/
lemma ch10_pow_sum3 (q : ℂ) (a b c : ℕ) :
    q^(a+b+c) = q^a * q^b * q^c := by
  rw [pow_add, pow_add]

/-- Power-sum helper (4 factors). -/
lemma ch10_pow_sum4 (q : ℂ) (a b c d : ℕ) :
    q^(a+b+c+d) = q^a * q^b * q^c * q^d := by
  rw [pow_add, pow_add, pow_add]

/-- Ratio form of the level-`m+1` summand. -/
lemma ch10_ratio_omega1 (q : ℂ) {c d s : ℕ}
    (hd1 : 1 ≤ d) (hH : ch10Hyp q (2*(d+s)+c+2)) :
    q ^ ((2*(d+s)+c+3-d)*d) * ch10gd q (2*(d+s)+c+2) d / ch10P q (2*(d+s)+c+2)
      = (q^((d+2*s+c)*d) / (ch10P q d * ch10P q (d+2*s+c+3)))
          * (q^d)^3 * (q^d - q^3*(q^d)*(q^s)^2*q^c) := by
  rw [ch10_omega1_tau q hH hd1 (by omega)]
  have hE : 2*(d+s)+c+3-d = d+2*s+c+3 := by omega
  rw [hE]
  have hEd : (d+2*s+c+3)*d = (d+2*s+c)*d + 3*d := by ring
  rw [hEd, pow_add]
  have hq3d : q^(3*d) = (q^d)^3 := by
    rw [show 3*d = d*3 by ring]
    exact pow_mul q d 3
  rw [hq3d]
  have hpow : q^(d+2*s+c+3) = q^3 * (q^d) * (q^s)^2 * q^c := by
    rw [show d+2*s+c+3 = 3 + d + 2*s + c by omega]
    rw [pow_add, pow_add, pow_add]
    rw [show 2*s = s*2 by ring, pow_mul q s 2]
  rw [hpow]
  have hP_d : ch10P q d ≠ 0 := hH d (by omega)
  have hP_n : ch10P q (d+2*s+c+3) ≠ 0 := hH (d+2*s+c+3) (by omega)
  field_simp [hP_d, hP_n]

/-- Ratio form of the level-`m` summand. -/
lemma ch10_ratio_omega0 (q : ℂ) {c d s : ℕ}
    (hd1 : 1 ≤ d) (hH : ch10Hyp q (2*(d+s)+c+2)) :
    q ^ ((2*(d+s)+c+1-d)*d) * ch10gd q (2*(d+s)+c) d / ch10P q (2*(d+s)+c)
      = (q^((d+2*s+c)*d) / (ch10P q d * ch10P q (d+2*s+c+3)))
          * (q^d) * ((q^d) - q*(q^d)*(q^s)^2*q^c)
          * (1 - q^2*(q^d)*(q^s)^2*q^c) * (1 - q^3*(q^d)*(q^s)^2*q^c) := by
  rw [ch10_omega0_tau q hH (by omega)]
  have hE : 2*(d+s)+c+1-d = d+2*s+c+1 := by omega
  rw [hE]
  have hPsucc : ch10P q (d+2*s+c+3) =
      ch10P q (d+2*s+c+1) * (1 - q^(d+2*s+c+2)) * (1 - q^(d+2*s+c+3)) := by
    rw [ch10P_succ q (d+2*s+c+2), ch10P_succ q (d+2*s+c+1)] <;> ring
  have hP_d : ch10P q d ≠ 0 := hH d (by omega)
  have hP_T : ch10P q (d+2*s+c+1) ≠ 0 := hH (d+2*s+c+1) (by omega)
  have hP_3 : ch10P q (d+2*s+c+3) ≠ 0 := hH (d+2*s+c+3) (by omega)
  simp only [div_mul_eq_mul_div]
  rw [div_eq_div_iff (mul_ne_zero hP_d hP_T) (mul_ne_zero hP_d hP_3), hPsucc]
  ring

/-- Ratio form of the certificate at `d+1`. -/
lemma ch10_ratio_Gs_succ (q : ℂ) {c d s : ℕ}
    (hd1 : 1 ≤ d) (hH : ch10Hyp q (2*(d+s)+c+2)) :
    ch10Gs q c (d+s) (d+1)
      = (q^((d+2*s+c)*d) / (ch10P q d * ch10P q (d+2*s+c+3)))
          * (q^d)*(q^s)^2*q^c * (q^2*(q^d)^2 + q*(q^d) - q^3*(q^d)^2*(q^s)^2*q^c)
            * (1 - q^3*(q^d)*(q^s)^2*q^c) := by
  unfold ch10Gs
  have hE1 : 2*(d+s)+c+1-(d+1) = d+2*s+c := by omega
  have hE2 : 2*(d+s)+c+3-(d+1) = d+2*s+c+2 := by omega
  rw [hE1, hE2]
  have hP_d : ch10P q d ≠ 0 := hH d (by omega)
  have hP_d1 : ch10P q (d+1) ≠ 0 := hH (d+1) (by omega)
  have hP_T2 : ch10P q (d+2*s+c+2) ≠ 0 := hH _ (by omega)
  have hP_T3 : ch10P q (d+2*s+c+3) ≠ 0 := hH _ (by omega)
  simp only [div_mul_eq_mul_div]
  rw [div_eq_div_iff (mul_ne_zero hP_d1 hP_T2) (mul_ne_zero hP_d hP_T3),
    ch10P_succ q d, ch10P_succ q (d+2*s+c+2)]
  ring

/-- Ratio form of the certificate at `d`. -/
lemma ch10_ratio_Gs (q : ℂ) {c d s : ℕ}
    (hd1 : 1 ≤ d) (hH : ch10Hyp q (2*(d+s)+c+2)) :
    ch10Gs q c (d+s) d
      = (q^((d+2*s+c)*d) / (ch10P q d * ch10P q (d+2*s+c+3)))
          * (q^d) * (1 - q^d) * ((q^d)^2 + q^d - q^3*(q^d)^2*(q^s)^2*q^c) := by
  unfold ch10Gs
  have hE : 2*(d+s)+c+1-d = d+2*s+c+1 := by omega
  have hE2 : 2*(d+s)+c+3-d = d+2*s+c+3 := by omega
  rw [hE, hE2]
  ring

/-- K3: the Gosper pointwise identity. -/
lemma ch10_Kstar_pointwise (q : ℂ) {c m d : ℕ} (hH : ch10Hyp q (2*m+c+2)) (hd : d ≤ m) :
    q ^ ((2*m+c+3-d)*d) * ch10gd q (2*m+c+2) d / ch10P q (2*m+c+2)
      - q ^ ((2*m+c+1-d)*d) * ch10gd q (2*m+c) d / ch10P q (2*m+c)
    = ch10Gs q c m (d+1) - ch10Gs q c m d := by
  rcases d with _ | e
  · rw [ch10_omega1_zero q hH, ch10_omega0_zero q (ch10Hyp_mono (by omega) hH)]
    have hGs0 : ch10Gs q c m 0 = 0 := by simp [ch10Gs]
    have hGs1 : ch10Gs q c m 1 =
        q^(2*m+c) * (q^2 + q - q^(2*m+c+3)) / ch10P q (2*m+c+2) := by
      unfold ch10Gs
      have hP1 : ch10P q 1 = 1 - q := by simp [ch10P, qPoch]
      have h1 : (2*m+c+1-1)*1 = 2*m+c := by omega
      have h2 : 2*m+c+3-1 = 2*m+c+2 := by omega
      rw [h1, h2, pow_one, hP1]
      have hq1 : 1 - q ≠ 0 := by
        simpa using ch10_one_sub_ne q hH (by omega) (by omega : 1 ≤ 2*m+c+2)
      have hPn2 : ch10P q (2*m+c+2) ≠ 0 := hH _ le_rfl
      field_simp [hq1, hPn2]
      ring
    have hmain : 1/ch10P q (2*m+c+2) - 1/ch10P q (2*m+c)
        = q^(2*m+c)*(q^2 + q - q^(2*m+c+3))/ch10P q (2*m+c+2) := by
      have hPn : ch10P q (2*m+c) ≠ 0 := hH (2*m+c) (by omega)
      have hPn2 : ch10P q (2*m+c+2) ≠ 0 := hH (2*m+c+2) le_rfl
      have hpow1 : q^(2*m+c+1) = q * q^(2*m+c) := by
        rw [show 2*m+c+1 = (2*m+c)+1 by omega, pow_succ]
        ring
      have hpow2 : q^(2*m+c+2) = q^2 * q^(2*m+c) := by
        rw [show 2*m+c+2 = 2 + (2*m+c) by omega, pow_add, pow_two]
      have hpow3 : q^(2*m+c+3) = q^3 * q^(2*m+c) := by
        rw [show 2*m+c+3 = 3 + (2*m+c) by omega, pow_add]
      have hPsucc : ch10P q (2*m+c+2) =
          ch10P q (2*m+c) * (1 - q^(2*m+c+1)) * (1 - q^(2*m+c+2)) := by
        rw [ch10P_succ q (2*m+c+1), ch10P_succ q (2*m+c), hpow1, hpow2]
      field_simp [hPn, hPn2]
      rw [hPsucc, hpow1, hpow2, hpow3]
      have hKS := ch10_kernel_S0 q (q^(2*m+c))
      linear_combination (ch10P q (2*m+c)) * hKS
    rw [hGs0, hGs1, sub_zero]
    exact hmain
  · obtain ⟨s, rfl⟩ : ∃ s, m = (e+1) + s := ⟨m - (e+1), by omega⟩
    have h1 := ch10_ratio_omega1 (q := q) (c := c) (d := e+1) (s := s) (by omega) hH
    have h0 := ch10_ratio_omega0 (q := q) (c := c) (d := e+1) (s := s) (by omega) hH
    have hg1 := ch10_ratio_Gs_succ (q := q) (c := c) (d := e+1) (s := s) (by omega) hH
    have hg0 := ch10_ratio_Gs (q := q) (c := c) (d := e+1) (s := s) (by omega) hH
    rw [h1, h0, hg1, hg0]
    have hKS := ch10_kernel_S q (q^(e+1)) (q^s) (q^c)
    linear_combination (q^((e+1+2*s+c)*(e+1)) / (ch10P q (e+1) * ch10P q (e+1+2*s+c+3))) * hKS

/-! ## K4–K6: the kernel identity (K★) -/

/-- A telescoping sum over `range n`. -/
lemma ch10_sum_range_sub (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1) - f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The certificate vanishes at `d = 0`. -/
lemma ch10_Gs_zero (q : ℂ) (c m : ℕ) : ch10Gs q c m 0 = 0 := by
  simp [ch10Gs]

/-- K4: the boundary identity. -/
lemma ch10_Kstar_boundary (q : ℂ) {c m : ℕ} (hH : ch10Hyp q (2*m+c+2)) :
    q ^ ((2*m+c+3-(m+1))*(m+1)) * ch10gd q (2*m+c+2) (m+1) / ch10P q (2*m+c+2)
      + ch10Gs q c m (m+1)
    = q^((m+1)^2 + c*(m+1)) / (ch10P q (m+1) * ch10P q (c+m+1)) := by
  have hqX2 : q^(2*(m+1)) = (q^(m+1))^2 := by
    rw [show 2*(m+1) = (m+1)*2 by ring]
    exact pow_mul q (m+1) 2
  have hqXmC : q^(m+c+2) = q * q^(m+1) * q^c := by
    rw [show m+c+2 = 1 + (m+1) + c by ring]
    rw [ch10_pow_sum3 q 1 (m+1) c, pow_one]
  have hqX2C : q^(2*m+c+3) = q * (q^(m+1))^2 * q^c := by
    rw [show 2*m+c+3 = 1 + 2*(m+1) + c by ring]
    rw [ch10_pow_sum3 q 1 (2*(m+1)) c, pow_one, hqX2]
  have hE1 : 2*m+c+3-(m+1) = m+c+2 := by omega
  have hEd : (m+c+2)*(m+1) = (m+c)*(m+1) + 2*(m+1) := by ring
  have hEdGs : (2*m+c+1-(m+1))*(m+1) = (m+c)*(m+1) := by
    have : 2*m+c+1-(m+1) = m+c := by omega
    rw [this]
  have hRHSexp : (m+1)^2 + c*(m+1) = (m+c)*(m+1) + (m+1) := by ring
  have hPsucc : ch10P q (m+c+2) = ch10P q (c+m+1) * (1 - q*q^(m+1)*q^c) := by
    rw [show m+c+2 = (c+m+1)+1 by omega, ch10P_succ q (c+m+1)]
    ring
  have hRHS : q^((m+1)^2 + c*(m+1)) / (ch10P q (m+1) * ch10P q (c+m+1))
      = (q^((m+c)*(m+1)) / (ch10P q (m+1) * ch10P q (m+c+2)))
          * (q^(m+1)) * (1 - q*q^(m+1)*q^c) := by
    have hP1 : ch10P q (m+1) ≠ 0 := hH _ (by omega)
    have hP2 : ch10P q (c+m+1) ≠ 0 := hH _ (by omega)
    have hfac : 1 - q*q^(m+1)*q^c ≠ 0 := by
      rw [← hqXmC]; exact ch10_one_sub_ne q hH (by omega) (by omega)
    rw [hPsucc]
    simp only [div_mul_eq_mul_div]
    rw [div_eq_div_iff (mul_ne_zero hP1 hP2) (mul_ne_zero hP1 (mul_ne_zero hP2 hfac))]
    ring
  rw [ch10_omega1_tau q hH (by omega) (by omega)]
  rw [hE1, hEd, pow_add, hqX2, hqXmC]
  unfold ch10Gs
  rw [hE1, hEdGs, hqX2, hqX2C]
  rw [hRHS]
  have hKS := ch10_kernel_SB q (q^(m+1)) (q^c)
  linear_combination (q^((m+c)*(m+1)) / (ch10P q (m+1) * ch10P q (m+c+2))) * hKS

/-- K5: the level step for (K★). -/
lemma ch10_Kstar_step (q : ℂ) {c m : ℕ} (hH : ch10Hyp q (2*m+c+2)) :
    ch10What q c (m+1) / ch10P q (2*m+c+2) - ch10What q c m / ch10P q (2*m+c)
      = q^((m+1)^2 + c*(m+1)) / (ch10P q (m+1) * ch10P q (c+m+1)) := by
  have h1 : ch10What q c (m+1) / ch10P q (2*m+c+2)
      = (∑ d ∈ Finset.range (m+1),
          q ^ ((2*m+c+3-d)*d) * ch10gd q (2*m+c+2) d / ch10P q (2*m+c+2))
        + q ^ ((2*m+c+3-(m+1))*(m+1)) * ch10gd q (2*m+c+2) (m+1) / ch10P q (2*m+c+2) := by
    have e2 : 2*(m+1)+c+1 = 2*m+c+3 := by ring
    have e1 : 2*(m+1)+c = 2*m+c+2 := by ring
    unfold ch10What
    rw [e2, e1, Finset.sum_div, Finset.sum_range_succ]
  have h0 : ch10What q c m / ch10P q (2*m+c)
      = ∑ d ∈ Finset.range (m+1),
          q ^ ((2*m+c+1-d)*d) * ch10gd q (2*m+c) d / ch10P q (2*m+c) := by
    unfold ch10What
    rw [Finset.sum_div]
  have hsub : (∑ d ∈ Finset.range (m+1),
          q ^ ((2*m+c+3-d)*d) * ch10gd q (2*m+c+2) d / ch10P q (2*m+c+2))
        - (∑ d ∈ Finset.range (m+1),
          q ^ ((2*m+c+1-d)*d) * ch10gd q (2*m+c) d / ch10P q (2*m+c))
      = ch10Gs q c m (m+1) - ch10Gs q c m 0 := by
    rw [← Finset.sum_sub_distrib, ← ch10_sum_range_sub (ch10Gs q c m) (m+1)]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' : d ≤ m := by have := Finset.mem_range.mp hd; omega
    exact ch10_Kstar_pointwise q hH hd'
  rw [h1, h0]
  linear_combination hsub + ch10_Kstar_boundary q hH - ch10_Gs_zero q c m

/-- K6: the kernel identity (K★). -/
lemma ch10_Kstar (q : ℂ) (c : ℕ) :
    ∀ m, ch10Hyp q (2*m+c) → ch10Lsum q c m = ch10What q c m / ch10P q (2*m+c) := by
  intro m
  induction m with
  | zero =>
    intro hH
    have hP0 : ch10P q 0 = 1 := by simp [ch10P, qPoch]
    have hL : ch10Lsum q c 0 = 1 / ch10P q c := by
      unfold ch10Lsum
      rw [Finset.sum_range_one, hP0]
      simp
    have hW : ch10What q c 0 = 1 := by
      unfold ch10What
      rw [Finset.sum_range_one, ch10_gd_zero q hH]
      simp
    rw [hL, hW]
    simp
  | succ m ih =>
    intro hH
    have hH' : ch10Hyp q (2*m+c) := ch10Hyp_mono (by omega) hH
    have hH2 : ch10Hyp q (2*m+c+2) := ch10Hyp_mono (by omega) hH
    have hstep := ch10_Kstar_step (q := q) (c := c) (m := m) hH2
    have hsplit : ch10Lsum q c (m+1) = ch10Lsum q c m
        + q^((m+1)^2 + c*(m+1)) / (ch10P q (m+1) * ch10P q (c+m+1)) := by
      unfold ch10Lsum
      rw [Finset.sum_range_succ, show c + (m+1) = c+m+1 by omega]
    rw [hsplit, ih hH', show 2*(m+1)+c = 2*m+c+2 by ring]
    linear_combination -hstep

/-! ## L6 and A1: from the kernel to the Bailey transformation -/

/-- `ch10W q r M = What (2r) (M-r)`. -/
lemma ch10What_eq_W (q : ℂ) {r M : ℕ} (hr : r ≤ M) :
    ch10W q r M = ch10What q (2*r) (M-r) := by
  unfold ch10W ch10What
  refine Finset.sum_nbij' (fun j => M - j) (fun d => M - d) ?hij ?hji ?hleft ?hright ?hterm
  · intro j hj
    have hjr : r ≤ j := (Finset.mem_Icc.mp hj).1
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
    rw [Finset.mem_range]
    omega
  · intro d hd
    have hd' : d < M - r + 1 := Finset.mem_range.mp hd
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
    omega
  · intro d hd
    have hd' : d < M - r + 1 := Finset.mem_range.mp hd
    omega
  · intro j hj
    have hjr : r ≤ j := (Finset.mem_Icc.mp hj).1
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
    have hcast : ((M - j : ℕ) : ℤ) = (M : ℤ) - (j : ℤ) := by omega
    have hexp : (M + j + 1) * (M - j) = (2 * (M - r) + 2 * r + 1 - (M - j)) * (M - j) := by
      have h1 : 2 * (M - r) + 2 * r = 2 * M := by omega
      rw [h1]
      have h2 : 2 * M + 1 - (M - j) = M + j + 1 := by omega
      rw [h2]
    have hn : 2 * (M - r) + 2 * r = 2 * M := by omega
    simp only [ch10gd]
    rw [hexp, hn, hcast]

/-- `ch10U q r M = What (2r+1) (M-r)`. -/
lemma ch10What_eq_U (q : ℂ) {r M : ℕ} (hr : r ≤ M) :
    ch10U q r M = ch10What q (2*r+1) (M-r) := by
  unfold ch10U ch10What
  refine Finset.sum_nbij' (fun j => M - j) (fun d => M - d) ?hij ?hji ?hleft ?hright ?hterm
  · intro j hj
    have hjr : r ≤ j := (Finset.mem_Icc.mp hj).1
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
    rw [Finset.mem_range]
    omega
  · intro d hd
    have hd' : d < M - r + 1 := Finset.mem_range.mp hd
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
    omega
  · intro d hd
    have hd' : d < M - r + 1 := Finset.mem_range.mp hd
    omega
  · intro j hj
    have hjr : r ≤ j := (Finset.mem_Icc.mp hj).1
    have hjM : j ≤ M := (Finset.mem_Icc.mp hj).2
    have hcast : ((M - j : ℕ) : ℤ) = (M : ℤ) - (j : ℤ) := by omega
    have hexp : (M + j + 2) * (M - j) = (2 * (M - r) + (2*r+1) + 1 - (M - j)) * (M - j) := by
      have h1 : 2 * (M - r) + (2*r+1) + 1 = 2 * M + 2 := by omega
      rw [h1]
      have h2 : 2 * M + 2 - (M - j) = M + j + 2 := by omega
      rw [h2]
    have hn : 2 * (M - r) + (2*r+1) = 2 * M + 1 := by omega
    simp only [ch10gd]
    rw [hexp, hn, hcast]

/-- A1: the finite Bailey transformation at `a = 1`, up to level `M`. -/
lemma ch10_bailey_a_upTo (q : ℂ) (M : ℕ) (alpha beta : ℕ → ℂ)
    (hH : ch10Hyp q (2*M))
    (hpair : ∀ n ≤ M, beta n =
      ∑ r ∈ Finset.range (n + 1), alpha r / (ch10P q (n - r) * ch10P q (n + r))) :
    (∑ n ∈ Finset.range (M + 1), q ^ (n ^ 2) * beta n) =
      1 / ch10P q (2 * M) *
        ∑ r ∈ Finset.range (M + 1), q ^ (r ^ 2) * alpha r * ch10W q r M := by
  have hstep1 : (∑ n ∈ Finset.range (M+1), q^(n^2) * beta n)
      = ∑ n ∈ Finset.range (M+1), ∑ r ∈ Finset.range (n+1),
          q^(n^2) * alpha r / (ch10P q (n-r) * ch10P q (n+r)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnM : n ≤ M := by have := Finset.mem_range.mp hn; omega
    rw [hpair n hnM, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hstep1]
  rw [ch10_triangle_swap (fun n r => q^(n^2) * alpha r / (ch10P q (n-r) * ch10P q (n+r))) M]
  have hinner : ∀ r ∈ Finset.range (M+1),
      (∑ i ∈ Finset.range (M - r + 1),
          q^((r+i)^2) * alpha r / (ch10P q ((r+i)-r) * ch10P q ((r+i)+r)))
        = q^(r^2) * alpha r * ch10Lsum q (2*r) (M-r) := by
    intro r hr
    have hcongr : (∑ i ∈ Finset.range (M - r + 1),
          q^((r+i)^2) * alpha r / (ch10P q ((r+i)-r) * ch10P q ((r+i)+r)))
        = ∑ i ∈ Finset.range (M - r + 1),
            q^(r^2) * alpha r * (q^(i^2 + (2*r)*i) / (ch10P q i * ch10P q ((2*r)+i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hsub : (r+i) - r = i := by omega
      have hadd : (r+i) + r = 2*r + i := by ring
      have hexp : (r+i)^2 = r^2 + (i^2 + (2*r)*i) := by ring
      rw [hsub, hadd, hexp, pow_add]
      ring
    rw [hcongr, ← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl hinner]
  have hK : ∀ r ∈ Finset.range (M+1),
      q^(r^2) * alpha r * ch10Lsum q (2*r) (M-r)
        = q^(r^2) * alpha r * ch10W q r M * (1 / ch10P q (2*M)) := by
    intro r hr
    have hrM : r ≤ M := by have := Finset.mem_range.mp hr; omega
    have hHr : ch10Hyp q (2*(M-r)+2*r) := ch10Hyp_mono (by omega) hH
    have hk := ch10_Kstar q (2*r) (M-r) hHr
    have e : 2*(M-r)+2*r = 2*M := by omega
    rw [hk, e, ← ch10What_eq_W q hrM]
    ring
  rw [Finset.sum_congr rfl hK, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-- A2: the finite Bailey transformation at `a = q`, up to level `M`. -/
lemma ch10_bailey_b_upTo (q : ℂ) (M : ℕ) (alpha beta : ℕ → ℂ)
    (hH : ch10Hyp q (2*M+1))
    (hpair : ∀ n ≤ M, beta n =
      ∑ r ∈ Finset.range (n + 1), alpha r / (ch10P q (n - r) * qPoch (q^2) q (n + r))) :
    (∑ n ∈ Finset.range (M + 1), q ^ (n ^ 2 + n) * beta n) =
      (1 - q) / ch10P q (2 * M + 1) *
        ∑ r ∈ Finset.range (M + 1), q ^ (r ^ 2 + r) * alpha r * ch10U q r M := by
  have hstep1 : (∑ n ∈ Finset.range (M+1), q^(n^2+n) * beta n)
      = ∑ n ∈ Finset.range (M+1), ∑ r ∈ Finset.range (n+1),
          q^(n^2+n) * alpha r / (ch10P q (n-r) * qPoch (q^2) q (n+r)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hnM : n ≤ M := by have := Finset.mem_range.mp hn; omega
    rw [hpair n hnM, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hstep1]
  have hstep2 : (∑ n ∈ Finset.range (M+1), ∑ r ∈ Finset.range (n+1),
          q^(n^2+n) * alpha r / (ch10P q (n-r) * qPoch (q^2) q (n+r)))
      = (1-q) * ∑ n ∈ Finset.range (M+1), ∑ r ∈ Finset.range (n+1),
          q^(n^2+n) * alpha r / (ch10P q (n-r) * ch10P q (n+r+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hnM : n ≤ M := by have := Finset.mem_range.mp hn; omega
    have hrn : r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hQ : qPoch (q^2) q (n+r) ≠ 0 := by
      intro hzero
      have h := ch10P_one_sub q (n+r)
      rw [hzero, mul_zero] at h
      exact hH (n+r+1) (by omega) h.symm
    have hPn1 : ch10P q (n+r+1) ≠ 0 := hH (n+r+1) (by omega)
    have hPnr : ch10P q (n-r) ≠ 0 := hH (n-r) (by omega)
    rw [← mul_div_assoc]
    rw [div_eq_div_iff (mul_ne_zero hPnr hQ) (mul_ne_zero hPnr hPn1)]
    rw [← ch10P_one_sub q (n+r)]
    ring
  rw [hstep2]
  rw [ch10_triangle_swap (fun n r => q^(n^2+n) * alpha r / (ch10P q (n-r) * ch10P q (n+r+1))) M]
  have hinner : ∀ r ∈ Finset.range (M+1),
      (∑ i ∈ Finset.range (M - r + 1),
          q^((r+i)^2 + (r+i)) * alpha r / (ch10P q ((r+i)-r) * ch10P q ((r+i)+r+1)))
        = q^(r^2+r) * alpha r * ch10Lsum q (2*r+1) (M-r) := by
    intro r hr
    have hcongr : (∑ i ∈ Finset.range (M - r + 1),
          q^((r+i)^2 + (r+i)) * alpha r / (ch10P q ((r+i)-r) * ch10P q ((r+i)+r+1)))
        = ∑ i ∈ Finset.range (M - r + 1),
            q^(r^2+r) * alpha r * (q^(i^2 + (2*r+1)*i) / (ch10P q i * ch10P q ((2*r+1)+i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hsub : (r+i) - r = i := by omega
      have hadd : (r+i) + r + 1 = (2*r+1) + i := by ring
      have hexp : (r+i)^2 + (r+i) = (r^2+r) + (i^2 + (2*r+1)*i) := by ring
      rw [hsub, hadd, hexp, pow_add]
      ring
    rw [hcongr, ← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl hinner]
  have hK : ∀ r ∈ Finset.range (M+1),
      q^(r^2+r) * alpha r * ch10Lsum q (2*r+1) (M-r)
        = q^(r^2+r) * alpha r * ch10U q r M * (1 / ch10P q (2*M+1)) := by
    intro r hr
    have hrM : r ≤ M := by have := Finset.mem_range.mp hr; omega
    have hHr : ch10Hyp q (2*(M-r)+(2*r+1)) := ch10Hyp_mono (by omega) hH
    have hk := ch10_Kstar q (2*r+1) (M-r) hHr
    have e : 2*(M-r)+(2*r+1) = 2*M+1 := by omega
    rw [hk, e, ← ch10What_eq_U q hrM]
    ring
  rw [Finset.sum_congr rfl hK]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-! ## Bailey kernel (BK) and unit pair (U1) -/

/-- B1: the Bailey-kernel pointwise identity (route-ch10.md §3.2). -/
lemma ch10_BK_pointwise (q : ℂ) {c m i : ℕ} (hH : ch10Hyp q (m+1+c)) (hi : i ≤ m) :
    (1 - q^(m+1)) * (1 - q^(m+1+c)) * ch10sB q c (m+1) i - ch10sB q c m i
      = ch10Gb q c (m+1) (i+1) - ch10Gb q c (m+1) i := by
  obtain ⟨s, rfl⟩ : ∃ s, m = i + s := ⟨m - i, by omega⟩
  have hsm : ch10sB q c (i+s) i = ch10sB q c (i+s+1) i * (1 - q^(s+1)) := by
    have hPi : ch10P q i ≠ 0 := hH i (by omega)
    have hPs : ch10P q s ≠ 0 := hH s (by omega)
    have hPci : ch10P q (c+i) ≠ 0 := hH (c+i) (by omega)
    have hfac : 1 - q^(s+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
    have hPsucc : ch10P q (s+1) = ch10P q s * (1 - q^(s+1)) := ch10P_succ q s
    simp only [ch10sB]
    rw [show (i+s) - i = s by omega, show i + s + 1 - i = s + 1 by omega, hPsucc]
    field_simp [hPi, hPs, hPci, hfac]
  have hg1 : ch10Gb q c (i+s+1) (i+1)
      = - ch10sB q c (i+s+1) i * q^(s+1) * (q^i)^2 * q^c * (1 - q^(s+1)) := by
    have hPi : ch10P q i ≠ 0 := hH i (by omega)
    have hPi1 : ch10P q (i+1) ≠ 0 := hH (i+1) (by omega)
    have hPs : ch10P q s ≠ 0 := hH s (by omega)
    have hPs1 : ch10P q (s+1) ≠ 0 := hH (s+1) (by omega)
    have hPci : ch10P q (c+i) ≠ 0 := hH (c+i) (by omega)
    have hPci1 : ch10P q (c+i+1) ≠ 0 := hH (c+i+1) (by omega)
    have hfac1 : 1 - q^(i+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
    have hfac2 : 1 - q^(c+i+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
    have hfac3 : 1 - q^(s+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
    have hPi1' : ch10P q (i+1) = ch10P q i * (1 - q^(i+1)) := ch10P_succ q i
    have hPci1' : ch10P q (c+i+1) = ch10P q (c+i) * (1 - q^(c+i+1)) := ch10P_succ q (c+i)
    have hPs1' : ch10P q (s+1) = ch10P q s * (1 - q^(s+1)) := ch10P_succ q s
    have hqci1 : q^(c+i+1) = q^c * q^i * q := by
      rw [show c+i+1 = c + i + 1 by omega, pow_add, pow_add, pow_one]
    have hfac2' : 1 - q^c*q^i*q ≠ 0 := by
      rw [← hqci1]; exact hfac2
    have hexp : (i+1)^2 + c*(i+1) = (i^2 + c*i) + (2*i+1+c) := by ring
    have hexp2 : q^(2*i+1+c) = (q^i)^2 * q^c * q := by
      rw [show 2*i+1+c = i*2 + 1 + c by ring]
      rw [pow_add, pow_add, pow_mul, pow_one]
      ring
    simp only [ch10Gb, ch10sB]
    rw [show i + s + 1 - (i+1) = s by omega, show i + s + 1 - i = s + 1 by omega]
    rw [show c + (i+1) = c+i+1 by omega]
    rw [hPi1', hPci1', hPs1', hqci1, hexp]
    rw [show q^((i^2+c*i) + (2*i+1+c)) = q^(i^2+c*i) * q^(2*i+1+c) by rw [pow_add]]
    rw [hexp2]
    field_simp [hPi, hPi1, hPs, hPs1, hPci, hPci1, hfac1, hfac2', hfac3]
    ring
  have hg0 : ch10Gb q c (i+s+1) i
      = - ch10sB q c (i+s+1) i * q^(s+1) * (1 - q^i) * (1 - q^c * q^i) := by
    rcases i with _ | i
    · simp [ch10Gb, ch10sB]
    · have hPi : ch10P q (i+1) ≠ 0 := hH (i+1) (by omega)
      have hPs : ch10P q s ≠ 0 := hH s (by omega)
      have hPs1 : ch10P q (s+1) ≠ 0 := hH (s+1) (by omega)
      have hPci : ch10P q (c+(i+1)) ≠ 0 := hH (c+(i+1)) (by omega)
      have hfac1 : 1 - q^(i+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
      have hfac2 : 1 - q^(c+(i+1)) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
      have hfac3 : 1 - q^(s+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
      have hPs1' : ch10P q (s+1) = ch10P q s * (1 - q^(s+1)) := ch10P_succ q s
      have hqci : q^(c+(i+1)) = q^c * q^(i+1) := by rw [pow_add]
      simp only [ch10Gb, ch10sB]
      rw [show (i+1) + s + 1 - (i+1) = s + 1 by omega, hPs1', hqci]
      field_simp [hPi, hPs, hPs1, hPci, hfac1, hfac2, hfac3]
  rw [hsm, hg1, hg0]
  have hq1 : q^(i+s+1) = q^i * q^(s+1) := by
    rw [show i+s+1 = i + (s+1) by omega, pow_add]
  have hq2 : q^(i+s+1+c) = q^i * q^(s+1) * q^c := by
    rw [show i+s+1+c = i + (s+1) + c by omega, pow_add, pow_add]
  rw [hq1, hq2]
  ring

/-- B2: the finite Bailey kernel sum (route-ch10.md §3.2). -/
lemma ch10_BK (q : ℂ) (c : ℕ) : ∀ m, ch10Hyp q (m+c) →
    ∑ i ∈ Finset.range (m+1), ch10sB q c m i = 1 / (ch10P q m * ch10P q (m+c)) := by
  intro m
  induction m with
  | zero =>
    intro hH
    have hP0 : ch10P q 0 = 1 := by simp [ch10P, qPoch]
    simp [ch10sB, hP0]
  | succ m ih =>
    intro hH
    have hHm : ch10Hyp q (m+c) := ch10Hyp_mono (by omega) hH
    have hIH := ih hHm
    set lam : ℂ := (1 - q^(m+1)) * (1 - q^(m+1+c)) with hlam
    have hfac1 : 1 - q^(m+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
    have hfac2 : 1 - q^(m+1+c) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
    have hPm : ch10P q m ≠ 0 := hHm m (by omega)
    have hPmc : ch10P q (m+c) ≠ 0 := hHm (m+c) (by omega)
    have hlam_ne : lam ≠ 0 := by
      rw [hlam]
      exact mul_ne_zero hfac1 hfac2
    have hsum : (∑ i ∈ Finset.range (m+1),
        (lam * ch10sB q c (m+1) i - ch10sB q c m i))
        = ∑ i ∈ Finset.range (m+1),
          (ch10Gb q c (m+1) (i+1) - ch10Gb q c (m+1) i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≤ m := by have := Finset.mem_range.mp hi; omega
      exact ch10_BK_pointwise q hH him
    have hLHS : (∑ i ∈ Finset.range (m+1),
        (lam * ch10sB q c (m+1) i - ch10sB q c m i))
        = lam * (∑ i ∈ Finset.range (m+1), ch10sB q c (m+1) i)
          - ∑ i ∈ Finset.range (m+1), ch10sB q c m i := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    have hRHS : (∑ i ∈ Finset.range (m+1),
        (ch10Gb q c (m+1) (i+1) - ch10Gb q c (m+1) i))
        = ch10Gb q c (m+1) (m+1) - ch10Gb q c (m+1) 0 :=
      ch10_sum_range_sub (fun i => ch10Gb q c (m+1) i) (m+1)
    have hGb0 : ch10Gb q c (m+1) 0 = 0 := by
      simp [ch10Gb]
    have hboundary : ch10Gb q c (m+1) (m+1) + lam * ch10sB q c (m+1) (m+1) = 0 := by
      simp only [ch10Gb, ch10sB, hlam]
      rw [show m+1-(m+1) = 0 by omega, pow_zero, show c+(m+1) = m+1+c by omega]
      ring
    have hstep : lam * (∑ i ∈ Finset.range (m+1), ch10sB q c (m+1) i)
        - ∑ i ∈ Finset.range (m+1), ch10sB q c m i
        = ch10Gb q c (m+1) (m+1) := by
      rw [← hLHS, hsum, hRHS, hGb0, sub_zero]
    have hstep2 : lam * (∑ i ∈ Finset.range (m+1), ch10sB q c (m+1) i)
        = ∑ i ∈ Finset.range (m+1), ch10sB q c m i + ch10Gb q c (m+1) (m+1) := by
      rw [sub_eq_iff_eq_add] at hstep
      simpa [add_comm] using hstep
    have hstep3 : lam * (∑ i ∈ Finset.range (m+1), ch10sB q c (m+1) i)
        = ∑ i ∈ Finset.range (m+1), ch10sB q c m i
          - lam * ch10sB q c (m+1) (m+1) := by
      rw [hstep2]
      have hb : ch10Gb q c (m+1) (m+1) = - lam * ch10sB q c (m+1) (m+1) := by
        linear_combination hboundary
      rw [hb]
      ring
    have hkey : lam * (∑ i ∈ Finset.range (m+2), ch10sB q c (m+1) i)
        = 1 / (ch10P q m * ch10P q (m+c)) := by
      rw [Finset.sum_range_succ, mul_add, hstep3, hIH]
      ring
    have hS : (∑ i ∈ Finset.range (m+2), ch10sB q c (m+1) i)
        = 1 / (ch10P q m * ch10P q (m+c)) / lam := by
      rw [eq_div_iff hlam_ne]
      rw [mul_comm]
      exact hkey
    rw [hS]
    have hPm1 : ch10P q (m+1) = ch10P q m * (1 - q^(m+1)) := ch10P_succ q m
    have hPmc1 : ch10P q (m+1+c) = ch10P q (m+c) * (1 - q^(m+1+c)) := by
      rw [show m+1+c = m+c+1 by omega]
      exact ch10P_succ q (m+c)
    rw [hlam, hPm1, hPmc1]
    field_simp [hPm, hPmc, hfac1, hfac2]

/-- B3a: the unit-pair pointwise certificate step (route-ch10.md §3.2). -/
lemma ch10_U1_step (q : ℂ) {n r : ℕ} (hH : ch10Hyp q (2*n))
    (hr1 : 1 ≤ r) (hrn : r ≤ n-1) :
    (q^n - 1) * ch10au q r / (ch10P q (n-r) * ch10P q (n+r))
      = ch10Gu q n (r+1) - ch10Gu q n r := by
  obtain ⟨s, rfl⟩ : ∃ s, n = r + s + 1 := ⟨n - r - 1, by omega⟩
  have hPs : ch10P q s ≠ 0 := hH s (by omega)
  have hPs1 : ch10P q (s+1) ≠ 0 := hH (s+1) (by omega)
  have hP2rs : ch10P q (2*r+s) ≠ 0 := hH (2*r+s) (by omega)
  have hP2rs1 : ch10P q (2*r+s+1) ≠ 0 := hH (2*r+s+1) (by omega)
  have hfac1 : 1 - q^(s+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
  have hfac2 : 1 - q^(2*r+s+1) ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
  have hPsucc : ch10P q (s+1) = ch10P q s * (1 - q^(s+1)) := ch10P_succ q s
  have hP2rsucc : ch10P q (2*r+s+1) = ch10P q (2*r+s) * (1 - q^(2*r+s+1)) := ch10P_succ q (2*r+s)
  have hq2 : q^(2*r+s+1) = (q^r)^2 * q^(s+1) := by
    rw [show 2*r+s+1 = r + r + (s+1) by ring, pow_add, pow_add]
    ring
  have hexp : (r+1)*r/2 = r*(r-1)/2 + r := by
    have hmul : (r+1)*r = r*(r-1) + r*2 := by
      obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      ring
    rw [hmul, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2)]
  have hqexp : q^((r+1)*r/2) = q^(r*(r-1)/2) * q^r := by
    rw [hexp, pow_add]
  have hr0 : r ≠ 0 := by omega
  simp only [ch10au, ch10Gu, hr0, if_false]
  rw [show r+s+1-r = s+1 by omega, show r+s+1+r = 2*r+s+1 by omega,
      show r+s+1-(r+1) = s by omega, show r+s+1+(r+1)-1 = 2*r+s+1 by omega,
      show 2*r+s+1-1 = 2*r+s by omega]
  rw [show r+1-1 = r by omega]
  rw [hPsucc, hP2rsucc]
  rw [show r+s+1 = r + (s+1) by omega, pow_add]
  field_simp [hPs, hP2rs, hfac1, hfac2]
  rw [hqexp]
  ring

/-- B3: the unit-pair sum at `a = 1` vanishes (route-ch10.md §3.2). -/
lemma ch10_U1 (q : ℂ) {n : ℕ} (hn : 1 ≤ n) (hH : ch10Hyp q (2*n)) :
    ∑ r ∈ Finset.range (n+1),
      ch10au q r / (ch10P q (n-r) * ch10P q (n+r)) = 0 := by
  have hqne : q^n - 1 ≠ 0 := by
    have h := ch10_one_sub_ne q hH (by omega) (by omega)
    intro hzero
    apply h
    linear_combination -hzero
  have hmain : (∑ r ∈ Finset.range (n+1),
      (q^n - 1) * (ch10au q r / (ch10P q (n-r) * ch10P q (n+r)))) = 0 := by
    rw [Finset.sum_range_succ']
    have hsplit : (∑ r ∈ Finset.range n,
        (q^n - 1) * (ch10au q (r+1) /
          (ch10P q (n-(r+1)) * ch10P q (n+(r+1)))))
        = (∑ r ∈ Finset.range (n-1),
            (q^n - 1) * (ch10au q (r+1) /
              (ch10P q (n-(r+1)) * ch10P q (n+(r+1)))))
          + (q^n - 1) * (ch10au q n / (ch10P q (n-n) * ch10P q (n+n))) := by
      conv_lhs => rw [show n = (n-1)+1 by omega]
      rw [Finset.sum_range_succ]
      rw [show (n-1)+1 = n by omega]
    rw [hsplit]
    have hmid : (∑ r ∈ Finset.range (n-1),
        (q^n - 1) * (ch10au q (r+1) /
          (ch10P q (n-(r+1)) * ch10P q (n+(r+1)))))
        = ch10Gu q n n - ch10Gu q n 1 := by
      have hcongr : (∑ r ∈ Finset.range (n-1),
          (q^n - 1) * (ch10au q (r+1) /
            (ch10P q (n-(r+1)) * ch10P q (n+(r+1)))))
          = ∑ r ∈ Finset.range (n-1),
            (ch10Gu q n (r+2) - ch10Gu q n (r+1)) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrn : r+1 ≤ n-1 := by have := Finset.mem_range.mp hr; omega
        rw [← mul_div_assoc, show r + 2 = r + 1 + 1 from rfl]
        exact ch10_U1_step q hH (by omega) hrn
      rw [hcongr]
      have := ch10_sum_range_sub (fun s => ch10Gu q n (s+1)) (n-1)
      simpa [show (n-1)+1 = n by omega] using this
    rw [hmid]
    have h0 : (q^n - 1) * (ch10au q 0 / (ch10P q (n-0) * ch10P q (n+0)))
        = ch10Gu q n 1 := by
      rw [← mul_div_assoc]
      have hPn : ch10P q n = ch10P q (n-1) * (1 - q^n) := by
        rw [show n = (n-1)+1 by omega]
        exact ch10P_succ q (n-1)
      have hPn1 : ch10P q (n-1) ≠ 0 := hH (n-1) (by omega)
      have hfac : 1 - q^n ≠ 0 := ch10_one_sub_ne q hH (by omega) (by omega)
      simp only [ch10au, ch10Gu, if_true]
      rw [show n-0 = n by omega, show n+0 = n by omega, show n+1-1 = n by omega, hPn]
      field_simp [hPn1, hfac]
      ring
    have hlast : (q^n - 1) * (ch10au q n / (ch10P q (n-n) * ch10P q (n+n)))
        = - ch10Gu q n n := by
      have hn0 : n ≠ 0 := by omega
      have hP0 : ch10P q 0 = 1 := by simp [ch10P, qPoch]
      have hP2n : ch10P q (2*n) = ch10P q (2*n-1) * (1 - q^(2*n)) := by
        have h := ch10P_succ q (2*n-1)
        rwa [show 2*n-1+1 = 2*n by omega] at h
      have hP2n1 : ch10P q (2*n-1) ≠ 0 := hH (2*n-1) (by omega)
      have hfac2 : 1 - q^(2*n) ≠ 0 := ch10_one_sub_ne q hH (by omega) le_rfl
      have hkey : (q^n - 1) * (1 + q^n) = -(1 - q^(2*n)) := by
        rw [show 2*n = n*2 by ring, pow_mul]; ring
      have hc : ∀ x : ℂ, x / ch10P q (2*n-1) * ch10P q (2*n-1) = x :=
        fun x => div_mul_cancel₀ x hP2n1
      simp only [ch10au, ch10Gu, hn0, if_false]
      rw [show n-n = 0 by omega, show n+n = 2*n by ring, hP2n]
      simp only [hP0, one_mul]
      rw [mul_div_assoc', div_eq_iff (mul_ne_zero hP2n1 hfac2)]
      linear_combination ((-1:ℂ)^n * q^(n*(n-1)/2)) * hkey
        + (1 - q^(2*n)) * hc ((-1:ℂ)^n * q^(n*(n-1)/2))
    rw [h0, hlast]
    ring
  have hmul : (q^n - 1) * (∑ r ∈ Finset.range (n+1),
      ch10au q r / (ch10P q (n-r) * ch10P q (n+r))) = 0 := by
    rw [Finset.mul_sum]
    exact hmain
  exact (mul_eq_zero.mp hmul).resolve_left hqne

/-- The exponent identity `j*(5j-1)/2 = 2j^2 + choose j 2`. -/
lemma ch10_exp_5j (j : ℕ) : j * (5*j - 1) / 2 = 2*j^2 + Nat.choose j 2 := by
  rcases j with _ | s
  · simp
  · rw [Nat.choose_two_right]
    have h5 : 5*(s+1) - 1 = 5*s + 4 := by omega
    have h : (s+1)*(5*(s+1)-1) = (s+1)*s + 2*(2*(s+1)^2) := by
      rw [h5]
      ring
    rw [h]
    rw [Nat.add_mul_div_left ((s+1)*s) (2*(s+1)^2) (by norm_num : 0 < 2)]
    have h1 : s + 1 - 1 = s := by omega
    rw [h1]
    ring

/-- B4: the Rogers--Ramanujan Bailey pair (route-ch10.md §3.2). -/
lemma ch10_RR_pair (q : ℂ) {n : ℕ} (hH : ch10Hyp q (2*n)) :
    ∑ r ∈ Finset.range (n+1),
      q^(r^2) * ch10au q r / (ch10P q (n-r) * ch10P q (n+r)) = 1 / ch10P q n := by
  have hU1 : ∀ k, 1 ≤ k → k ≤ n → ∑ r ∈ Finset.range (k+1),
      ch10au q r / (ch10P q (k-r) * ch10P q (k+r)) = 0 := by
    intro k hk1 hkn
    exact ch10_U1 q hk1 (ch10Hyp_mono (by omega) hH)
  -- Step 1: expand each term using B2 with c = 2r, m = n-r.
  have hstep1 : (∑ r ∈ Finset.range (n+1),
        q^(r^2) * ch10au q r / (ch10P q (n-r) * ch10P q (n+r)))
      = ∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
          ch10au q r * q^((r+i)^2) /
            (ch10P q i * ch10P q ((n-r)-i) * ch10P q (2*r+i)) := by
    apply Finset.sum_congr rfl
    intro r hr
    have hrn : r ≤ n := by have := Finset.mem_range.mp hr; omega
    have hHr : ch10Hyp q ((n-r)+2*r) := ch10Hyp_mono (by omega) hH
    have hBK := ch10_BK q (2*r) (n-r) hHr
    have hden : ch10P q (n-r+2*r) = ch10P q (n+r) := by
      rw [show n-r+2*r = n+r by omega]
    rw [hden] at hBK
    rw [div_eq_mul_one_div, ← hBK, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n-r := by have := Finset.mem_range.mp hi; omega
    have hPi : ch10P q i ≠ 0 := hH i (by omega)
    have hPnri : ch10P q ((n-r)-i) ≠ 0 := hH ((n-r)-i) (by omega)
    have hP2ri : ch10P q (2*r+i) ≠ 0 := hH (2*r+i) (by omega)
    have hden_ne : ch10P q i * ch10P q ((n-r)-i) * ch10P q (2*r+i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hPi hPnri) hP2ri
    simp only [ch10sB]
    have hexp : q^(r^2) * q^(i^2 + 2*r*i) = q^((r+i)^2) := by
      rw [← pow_add, show r^2 + (i^2+2*r*i) = (r+i)^2 by ring]
    field_simp [hden_ne]
    rw [mul_comm (q^(r^2)) (ch10au q r), mul_assoc, hexp]
  -- Step 2: reindex the inner summand as F (r+i) r.
  have hstep2 : (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
        ch10au q r * q^((r+i)^2) /
          (ch10P q i * ch10P q ((n-r)-i) * ch10P q (2*r+i)))
      = ∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
          ch10au q r * q^((r+i)^2) /
            (ch10P q ((r+i)-r) * ch10P q (n-(r+i)) * ch10P q ((r+i)+r)) := by
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro i hi
    rw [show r+i-r = i by omega, show n-(r+i) = (n-r)-i by omega,
        show r+i+r = 2*r+i by ring]
  -- Step 3: the triangle swap.
  have hstep3 : (∑ r ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n-r+1),
        ch10au q r * q^((r+i)^2) /
          (ch10P q ((r+i)-r) * ch10P q (n-(r+i)) * ch10P q ((r+i)+r)))
      = ∑ k ∈ Finset.range (n+1), ∑ r ∈ Finset.range (k+1),
          ch10au q r * q^(k^2) /
            (ch10P q (k-r) * ch10P q (n-k) * ch10P q (k+r)) := by
    rw [ch10_triangle_swap
      (fun k r => ch10au q r * q^(k^2) /
        (ch10P q (k-r) * ch10P q (n-k) * ch10P q (k+r))) n]
  -- Step 4: factor out q^(k^2) / P(n-k).
  have hstep4 : (∑ k ∈ Finset.range (n+1), ∑ r ∈ Finset.range (k+1),
        ch10au q r * q^(k^2) /
          (ch10P q (k-r) * ch10P q (n-k) * ch10P q (k+r)))
      = ∑ k ∈ Finset.range (n+1), q^(k^2) / ch10P q (n-k) *
          ∑ r ∈ Finset.range (k+1),
            ch10au q r / (ch10P q (k-r) * ch10P q (k+r)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hPnk : ch10P q (n-k) ≠ 0 := hH (n-k) (by omega)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hPr : r ≤ k := by have := Finset.mem_range.mp hr; omega
    have hPkr : ch10P q (k-r) ≠ 0 := hH (k-r) (by omega)
    have hPkr' : ch10P q (k+r) ≠ 0 := hH (k+r) (by omega)
    field_simp [hPnk, hPkr, hPkr']
  -- Step 5: only k = 0 survives.
  have hstep5 : (∑ k ∈ Finset.range (n+1), q^(k^2) / ch10P q (n-k) *
        ∑ r ∈ Finset.range (k+1),
          ch10au q r / (ch10P q (k-r) * ch10P q (k+r))) = 1 / ch10P q n := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · simp [ch10au, ch10P, qPoch]
    · intro k hk hk0
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [hU1 k hk1 hkn, mul_zero]
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]

end
end RamanujanLostNotebook.PartI


