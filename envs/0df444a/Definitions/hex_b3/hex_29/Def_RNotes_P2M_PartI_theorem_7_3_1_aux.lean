-- Prove2me | Definitions.hex_b3.hex_29.Def_RNotes_P2M_PartI_theorem_7_3_1_aux
-- name    : RNotes_P2M_PartI_theorem_7_3_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T22:05:34.14163+00:00
-- url     : https://prove2.me/theorems/b32908fa-dde7-5476-a936-8f6777b52b11
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_3_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_3_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_3_1_aux of the rnote repository at 7bfd455e.

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_87.hex_ab.Def_RamanujanLostNotebook_PartI_ch07_ch07EvenModel
import Definitions.hex_32.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Gauss
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_00.hex_a9.Def_RamanujanLostNotebook_PartI_ch07_ch07PochConverges
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
import Definitions.hex_8d.hex_29.Def_RamanujanLostNotebook_PartI_ch07_ch07Product
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_b3.hex_24.Def_RNotes_P2M_PartI_lemma_7_3_1_aux
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Definitions.hex_74.hex_d1.Def_RNotes_P2M_PartI_lemma_14_2_2_b
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.Analysis.Fourier.ZMod

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for Theorem 7.3.1 (even-character product asymptotic)

Pairing, Jacobi triple product, theta functional equation, and the limit.
No `# Prove2Me node` header: this is a helper file imported by `theorem_7_3_1`.
-/
namespace RNotes.P2M.PartI.Theorem731

open RamanujanLostNotebook.PartI
open RNotes.P2M.PartI.Lemma731
open Filter Topology
open scoped BigOperators

variable {k : ℕ} {χ : ℕ → ℝ}

/-- C1: for an even character, `χ (k - r) = χ r`. -/
lemma ch07_neg_even [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (heven : χ (k - 1) = 1) {r : ℕ} (hr : r < k) : χ (k - r) = χ r := by
  let ψ : DirichletCharacter ℂ k := ch07ToDirichlet hk hprim.1
  have hψeven : ψ.Even := by
    rw [DirichletCharacter.Even]
    rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
    rw [ch07ToDirichlet_apply_val hk hprim.1]
    have hneg1 : (-1 : ZMod k) = ((k - 1 : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    rw [hneg1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact_mod_cast heven
  have h1 : ψ ((k - r : ℕ) : ZMod k) = (χ (k - r) : ℂ) := by
    rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
    rw [ch07ToDirichlet_apply_nat hk hprim.1 (k - r)]
    by_cases hr0 : r = 0
    · subst r
      rw [Nat.sub_zero, Nat.mod_self, ← hprim.1.2.2.1 0]
      simp
    · rw [Nat.mod_eq_of_lt (by omega)]
  have h2 : ψ (r : ZMod k) = (χ r : ℂ) := by
    rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
    rw [ch07ToDirichlet_apply_nat hk hprim.1 r, Nat.mod_eq_of_lt hr]
  have h3 : ((k - r : ℕ) : ZMod k) = -(r : ZMod k) := by
    rw [Nat.cast_sub (by omega : r ≤ k)]
    simp
  have h4 : ψ (-(r : ZMod k)) = ψ (r : ZMod k) :=
    DirichletCharacter.Even.eval_neg ψ r hψeven
  have h5 : (χ (k - r) : ℂ) = (χ r : ℂ) := by
    rw [← h1, h3, h4, ← h2]
  exact_mod_cast h5

/-- C2: the sum of a nonprincipal character over a period is zero. -/
lemma ch07_sum_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    (∑ r ∈ Finset.Icc 1 (k - 1), χ r) = 0 := by
  let ψ : MulChar (ZMod k) ℂ := ch07ToDirichlet hk hprim.1
  have hψne : ψ ≠ 1 := by
    intro h1
    obtain ⟨n, hcop, hn⟩ := hprim.2.1
    have hunit : IsUnit (n : ZMod k) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.coprime_iff_gcd_eq_one.mpr hcop
    have hcongr := DFunLike.congr_fun h1 (n : ZMod k)
    rw [ch07ToDirichlet_apply_val hk hprim.1, ZMod.val_natCast,
      MulChar.one_apply hunit] at hcongr
    have hper : χ (n % k) = χ n := (periodic_eq_mod hprim.1.2.2.1 n).symm
    rw [hper, hn] at hcongr
    exact (by norm_num : ((-1 : ℝ) : ℂ) ≠ 1) hcongr
  have hsum : (∑ a : ZMod k, ψ a) = 0 := MulChar.sum_eq_zero_of_ne_one hψne
  have hsum_range : (∑ r ∈ Finset.range k, (χ r : ℂ)) = 0 := by
    rw [← hsum, sum_zmod_eq_sum_range]
    rw [show (∑ r ∈ Finset.range k, ψ (r : ZMod k)) =
        ∑ r ∈ Finset.range k, (χ (r % k) : ℂ) from
      Finset.sum_congr rfl (fun r _ => ch07ToDirichlet_apply_nat hk hprim.1 r)]
    rw [show (∑ r ∈ Finset.range k, (χ (r % k) : ℂ)) = ∑ r ∈ Finset.range k, (χ r : ℂ) from
      Finset.sum_congr rfl (fun r _ => by
        rw [periodic_eq_mod hprim.1.2.2.1 r])]
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : χ 0 = 0 := (hprim.1.2.2.2.2.1 0).mpr (by
    rw [Nat.gcd_zero_left]; omega)
  rw [hrange, Finset.sum_insert (by simp)] at hsum_range
  rw [h0] at hsum_range
  simp only [Complex.ofReal_zero, zero_add] at hsum_range
  have hcast : ((∑ r ∈ Finset.Icc 1 (k - 1), χ r : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum]
    exact hsum_range
  exact_mod_cast hcast

/-- `ch07Poch k r x` is the real `(e^{-rx};e^{-kx})_∞`. -/
lemma ch07Poch_eq_qPochR {k r : ℕ} (x : ℝ) (hx : 0 < x) (hk : 0 < k) :
    ch07Poch k r x =
      RNotes.PartI.Chapter02.qPochR (Real.exp (-(r : ℝ) * x))
        (Real.exp (-(k : ℝ) * x)) := by
  have hq0 : 0 < Real.exp (-(k : ℝ) * x) := Real.exp_pos _
  have hq1 : Real.exp (-(k : ℝ) * x) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hq : |Real.exp (-(k : ℝ) * x)| < 1 := by
    simpa [abs_of_pos hq0] using hq1
  have hcast := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast
    (Real.exp (-(r : ℝ) * x)) (Real.exp (-(k : ℝ) * x)) hq
  have hre := congrArg Complex.re hcast
  simpa [ch07Poch, qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
    RNotes.PartI.Chapter03.poch] using hre.symm

/-- Positivity of the residue products. -/
lemma ch07Poch_pos {k r : ℕ} (x : ℝ) (hx : 0 < x) (hk : 0 < k)
    (hr : 0 < r) : 0 < ch07Poch k r x := by
  rw [ch07Poch_eq_qPochR x hx hk]
  apply RNotes.PartI.Chapter02.qPochR_pos
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    nlinarith
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith

/-- The complex value of `ch07Poch` is the infinite q-Pochhammer product. -/
lemma ch07Poch_cast {k r : ℕ} (x : ℝ) (hx : 0 < x) (hk : 0 < k) :
    (ch07Poch k r x : ℂ) = RNotes.qPochhammerInfinity
      (((Real.exp (-x) : ℝ) : ℂ) ^ r) (((Real.exp (-x) : ℝ) : ℂ) ^ k) := by
  rw [ch07Poch_eq_qPochR x hx hk]
  have hq0 : 0 < Real.exp (-(k : ℝ) * x) := Real.exp_pos _
  have hq1 : Real.exp (-(k : ℝ) * x) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hq : |Real.exp (-(k : ℝ) * x)| < 1 := by
    simpa [abs_of_pos hq0] using hq1
  have hcast := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast
    (Real.exp (-(r : ℝ) * x)) (Real.exp (-(k : ℝ) * x)) hq
  have hr_real : Real.exp (-(r : ℝ) * x) = (Real.exp (-x)) ^ r := by
    rw [show -(r : ℝ) * x = (r : ℝ) * (-x) by ring, Real.exp_nat_mul]
  have hk_real : Real.exp (-(k : ℝ) * x) = (Real.exp (-x)) ^ k := by
    rw [show -(k : ℝ) * x = (k : ℝ) * (-x) by ring, Real.exp_nat_mul]
  rw [hr_real, hk_real] at hcast ⊢
  push_cast at hcast ⊢
  simpa [RNotes.PartI.Chapter03.poch] using hcast

/-- T2: pairing step. -/
lemma ch07Product_pairing (x : ℝ) (hx : 0 < x) (hk : 3 < k)
    (hprim : ch07Primitive k χ) (heven : χ (k - 1) = 1) :
    ch07Product k χ x = ∏ r ∈ Finset.Icc 1 (k - 1),
      (ch07Poch k r x * ch07Poch k (k - r) x) ^ (-χ r / 2) := by
  have hkpos : 0 < k := by omega
  have hPpos : ∀ r ∈ Finset.Icc 1 (k - 1), 0 < ch07Poch k r x := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    exact ch07Poch_pos x hx hkpos (lt_of_lt_of_le (by norm_num) hr1)
  have hkr : ∀ r ∈ Finset.Icc 1 (k - 1), k - r ∈ Finset.Icc 1 (k - 1) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
    simp only [Finset.mem_Icc]
    omega
  unfold ch07Product
  have hsplit : (∏ r ∈ Finset.Icc 1 (k - 1),
        (ch07Poch k r x * ch07Poch k (k - r) x) ^ (-χ r / 2))
      = (∏ r ∈ Finset.Icc 1 (k - 1), (ch07Poch k r x) ^ (-χ r / 2)) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (ch07Poch k (k - r) x) ^ (-χ r / 2)) := by
    rw [show (∏ r ∈ Finset.Icc 1 (k - 1),
        (ch07Poch k r x * ch07Poch k (k - r) x) ^ (-χ r / 2))
        = ∏ r ∈ Finset.Icc 1 (k - 1),
          (ch07Poch k r x) ^ (-χ r / 2) * (ch07Poch k (k - r) x) ^ (-χ r / 2) from
      Finset.prod_congr rfl (fun r hr =>
        Real.mul_rpow (hPpos r hr).le (hPpos (k - r) (hkr r hr)).le)]
    rw [Finset.prod_mul_distrib]
  rw [hsplit]
  haveI : NeZero k := ⟨by omega⟩
  have hreindex : (∏ r ∈ Finset.Icc 1 (k - 1),
        (ch07Poch k (k - r) x) ^ (-χ r / 2))
      = ∏ r ∈ Finset.Icc 1 (k - 1), (ch07Poch k r x) ^ (-χ r / 2) := by
    refine Finset.prod_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
    · intro r hr
      exact hkr r hr
    · intro r1 hr1 r2 hr2 h
      have h1 := (Finset.mem_Icc.mp hr1)
      have h2 := (Finset.mem_Icc.mp hr2)
      omega
    · intro b hb
      refine ⟨k - b, hkr b hb, ?_⟩
      have h1 := (Finset.mem_Icc.mp hb)
      omega
    · intro r hr
      rw [ch07_neg_even (by omega) hprim heven (by
        have := (Finset.mem_Icc.mp hr).2; omega)]
  rw [hreindex, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r hr
  rw [← Real.rpow_add (hPpos r hr)]
  congr 1
  ring


/-- T3: the Jacobi triple product in the `P_r` form. -/
lemma triple_product (x : ℝ) (hx : 0 < x) (hk : 3 < k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    (ch07Poch k r x * ch07Poch k (k - r) x * ch07Poch k k x : ℂ) =
      RNotes.ramanujanTheta (-(((Real.exp (-x) : ℝ) : ℂ) ^ r))
        (-(((Real.exp (-x) : ℝ) : ℂ) ^ (k - r))) := by
  have hkpos : 0 < k := by omega
  have hkrpos : 0 < k - r := by omega
  have hrpos : 0 < r := by omega
  have hQ0 : ((Real.exp (-x) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; exact (Real.exp_pos _).ne'
  have hQnorm : ‖((Real.exp (-x) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hjtp := p71_jtpNeg (((Real.exp (-x) : ℝ) : ℂ)) hQ0 hQnorm r (k - r) (by omega)
  rw [show r + (k - r) = k by omega] at hjtp
  rw [hjtp]
  push_cast
  rw [ch07Poch_cast (k := k) (r := r) x hx hkpos,
      ch07Poch_cast (k := k) (r := k - r) x hx hkpos,
      ch07Poch_cast (k := k) (r := k) x hx hkpos]
  have hexp : Complex.exp (-↑x) = ((Real.exp (-x) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [hexp]

lemma neg_one_zpow_natAbs (n : ℤ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  rw [neg_one_zpow_eq_ite, neg_one_pow_eq_ite]
  by_cases h : Even n
  · rw [if_pos h, if_pos (Int.natAbs_even.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (Int.natAbs_even.mp h'))]

lemma exp_pi_I_int (n : ℤ) :
    Complex.exp (Real.pi * Complex.I * n) = (-1 : ℂ) ^ n.natAbs := by
  rw [show Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (Real.pi * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_natAbs]

lemma jacobiTheta₂_term_add_half (n : ℤ) (z τ : ℂ) :
    jacobiTheta₂_term n (1/2 + z) τ =
      Complex.exp (Real.pi * Complex.I * n) * jacobiTheta₂_term n z τ := by
  rw [jacobiTheta₂_term, jacobiTheta₂_term]
  rw [show 2 * Real.pi * Complex.I * (n : ℂ) * (1/2 + z) + Real.pi * Complex.I * (n : ℂ)^2 * τ
      = Real.pi * Complex.I * (n : ℂ) +
        (2 * Real.pi * Complex.I * (n : ℂ) * z + Real.pi * Complex.I * (n : ℂ)^2 * τ) by ring]
  rw [Complex.exp_add]

/-- The theta summand, with negative powers, equals the Jacobi theta summand. -/
lemma neg_theta_summand (x : ℝ) (hx : 0 < x) (hk : 3 < k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) (n : ℤ) :
    RNotes.ramanujanThetaTerm (-(((Real.exp (-x) : ℝ) : ℂ) ^ r))
        (-(((Real.exp (-x) : ℝ) : ℂ) ^ (k - r))) n =
      jacobiTheta₂_term n (1/2 + Complex.I * (((r : ℝ) - (k : ℝ)/2) * x / (2 * Real.pi)))
        (Complex.I * (((k : ℝ) * x) / (2 * Real.pi))) := by
  rw [p71_term_neg]
  have hsum := ramanujanTheta_summand (r : ℝ) ((k - r : ℕ) : ℝ) (by exact_mod_cast hr1)
    (by exact_mod_cast (by omega : 0 < k - r)) (Real.exp (-x)) (Real.exp_pos _) n
  rw [Real.log_exp] at hsum
  simp only [Complex.ofReal_neg, neg_neg] at hsum
  have hL : RNotes.ramanujanThetaTerm (((Real.exp (-x) : ℝ) : ℂ) ^ r)
      (((Real.exp (-x) : ℝ) : ℂ) ^ (k - r)) n =
      (↑((Real.exp (-x)).rpow (r:ℝ)) : ℂ) ^ (n*(n+1)/2).toNat *
        (↑((Real.exp (-x)).rpow (((k - r : ℕ) : ℝ))) : ℂ) ^ (n*(n-1)/2).toNat := by
    simp [RNotes.ramanujanThetaTerm, RNotes.thetaForwardExponent,
      RNotes.thetaBackwardExponent, Real.rpow_natCast, Complex.ofReal_pow]
  rw [hL, hsum]
  push_cast
  rw [jacobiTheta₂_term_add_half, exp_pi_I_int]
  congr 1
  · congr 1
    · push_cast [Nat.cast_sub (by omega : r ≤ k)]
      ring
    · push_cast [Nat.cast_sub (by omega : r ≤ k)]
      ring

/-- T4: the theta function is a Jacobi theta function. -/
lemma theta_eq_jacobi (x : ℝ) (hx : 0 < x) (hk : 3 < k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    RNotes.ramanujanTheta (-(((Real.exp (-x) : ℝ) : ℂ) ^ r))
        (-(((Real.exp (-x) : ℝ) : ℂ) ^ (k - r))) =
      jacobiTheta₂ (1/2 + Complex.I * (((r : ℝ) - (k : ℝ)/2) * x / (2 * Real.pi)))
        (Complex.I * (((k : ℝ) * x) / (2 * Real.pi))) := by
  rw [RNotes.ramanujanTheta, jacobiTheta₂]
  exact tsum_congr (fun n => neg_theta_summand x hx hk hr1 hrk n)

/-- T5, fact 1: `-I * (I * b) = b`. -/
lemma t5_fact1 (k : ℕ) (x : ℝ) :
    -Complex.I * (Complex.I * (((k : ℝ) * x) / (2 * Real.pi) : ℂ)) =
      (((k : ℝ) * x / (2 * Real.pi) : ℝ) : ℂ) := by
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

/-- T5, fact 3: the exponent identity `-π I z²/τ`. -/
lemma t5_fact3 (k r : ℕ) (x : ℝ) (hx : 0 < x) (hk : 3 < k) :
    -Real.pi * Complex.I *
      (1/2 + Complex.I * (((r : ℝ) - (k : ℝ)/2) * x / (2 * Real.pi)))^2 /
        (Complex.I * (((k : ℝ) * x) / (2 * Real.pi))) =
      ((-Real.pi^2 / (2 * (k : ℝ) * x) : ℝ) : ℂ) +
        ((((r : ℝ) - (k : ℝ)/2)^2 * x / (2 * (k : ℝ)) : ℝ) : ℂ) +
        (-Complex.I * Real.pi * ((r : ℝ)/(k : ℝ) - 1/2) : ℂ) := by
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτne : Complex.I * (((k : ℝ) * x) / (2 * Real.pi) : ℂ) ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    push_cast
    exact div_ne_zero (mul_ne_zero hk0 hx0) (mul_ne_zero (by norm_num) hpi)
  rw [div_eq_iff hτne]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq] <;> ring

/-- T5, fact 4: `z / τ`. -/
lemma t5_fact4 (k r : ℕ) (x : ℝ) (hx : 0 < x) (hk : 3 < k) :
    (1/2 + Complex.I * (((r : ℝ) - (k : ℝ)/2) * x / (2 * Real.pi))) /
      (Complex.I * (((k : ℝ) * x) / (2 * Real.pi))) =
      ((r : ℝ)/(k : ℝ) - 1/2 - Complex.I * (Real.pi / ((k : ℝ) * x)) : ℂ) := by
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτne : Complex.I * (((k : ℝ) * x) / (2 * Real.pi) : ℂ) ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    push_cast
    exact div_ne_zero (mul_ne_zero hk0 hx0) (mul_ne_zero (by norm_num) hpi)
  rw [div_eq_iff hτne]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq] <;> ring

/-- T5, fact 5: `-1 / τ`. -/
lemma t5_fact5 (k : ℕ) (x : ℝ) (hx : 0 < x) (hk : 3 < k) :
    -1 / (Complex.I * (((k : ℝ) * x) / (2 * Real.pi))) =
      (Complex.I * ((2 * Real.pi / ((k : ℝ) * x)) : ℝ) : ℂ) := by
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hx)
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτne : Complex.I * (((k : ℝ) * x) / (2 * Real.pi) : ℂ) ≠ 0 := by
    apply mul_ne_zero Complex.I_ne_zero
    push_cast
    exact div_ne_zero (mul_ne_zero hk0 hx0) (mul_ne_zero (by norm_num) hpi)
  rw [div_eq_iff hτne]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq] <;> ring

/-- T5: the theta functional equation in explicit form. -/
lemma theta_functional (x : ℝ) (hx : 0 < x) (hk : 3 < k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    jacobiTheta₂ (1/2 + Complex.I * (((r : ℝ) - (k : ℝ)/2) * x / (2 * Real.pi)))
        (Complex.I * (((k : ℝ) * x) / (2 * Real.pi))) =
      ((Real.sqrt (2 * Real.pi / ((k : ℝ) * x)) : ℝ) : ℂ) *
        Complex.exp ((-Real.pi^2 / (2 * (k : ℝ) * x) : ℝ) : ℂ) *
        Complex.exp ((((r : ℝ) - (k : ℝ)/2)^2 * x / (2 * (k : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-Complex.I * Real.pi * ((r : ℝ)/(k : ℝ) - 1/2) : ℂ)) *
        jacobiTheta₂ (((r : ℝ)/(k : ℝ) - 1/2 - Complex.I * (Real.pi / ((k : ℝ) * x)) : ℂ))
          (Complex.I * ((2 * Real.pi / ((k : ℝ) * x)) : ℂ)) := by
  set z : ℂ := 1/2 + Complex.I * (((r : ℝ) - (k : ℝ)/2) * x / (2 * Real.pi)) with hz
  set τ : ℂ := Complex.I * (((k : ℝ) * x) / (2 * Real.pi)) with hτ
  have hkpos : 0 < k := by omega
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hkpos
  have hkne : (k:ℝ) ≠ 0 := ne_of_gt hkR
  have hxne : x ≠ 0 := ne_of_gt hx
  have hfe := jacobiTheta₂_functional_equation z τ
  have h1 : -Complex.I * τ = (((k:ℝ) * x / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hτ]
    exact t5_fact1 k x
  have hsqrt_real : Real.sqrt (2 * Real.pi / ((k:ℝ) * x)) =
      (Real.sqrt ((k:ℝ) * x / (2 * Real.pi)))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp [hkne, hxne, Real.pi_ne_zero]
  have h2 : 1 / (-Complex.I * τ) ^ (1/2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / ((k:ℝ) * x)) : ℝ) : ℂ) := by
    rw [h1]
    have hx' : 0 ≤ (k:ℝ) * x / (2 * Real.pi) := by positivity
    rw [show ((1/2:ℂ)) = ((1/2:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_cpow hx' (1/2), ← Real.sqrt_eq_rpow]
    rw [one_div, ← Complex.ofReal_inv, hsqrt_real]
  have h3 : Complex.exp (-Real.pi * Complex.I * z^2 / τ) =
      Complex.exp ((-Real.pi^2 / (2 * (k:ℝ) * x) : ℝ) : ℂ) *
        Complex.exp ((((r:ℝ) - (k:ℝ)/2)^2 * x / (2 * (k:ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-Complex.I * Real.pi * ((r:ℝ)/(k:ℝ) - 1/2) : ℂ)) := by
    rw [hz, hτ]
    have hexp := t5_fact3 k r x hx hk
    rw [hexp, Complex.exp_add, Complex.exp_add]
  have h4 : z / τ = ((r:ℝ)/(k:ℝ) - 1/2 - Complex.I * (Real.pi / ((k:ℝ) * x)) : ℂ) := by
    rw [hz, hτ]
    exact t5_fact4 k r x hx hk
  have h5 : -1/τ = (Complex.I * ((2 * Real.pi / ((k:ℝ) * x)) : ℝ) : ℂ) := by
    rw [hτ]
    exact t5_fact5 k x hx hk
  rw [h2, h3, h4, h5] at hfe
  rw [hfe]
  push_cast
  ring

/-- The dual theta summand, as a phase times a Gaussian. -/
lemma dual_theta_term (k r : ℕ) (x : ℝ) (hx : 0 < x) (hk : 3 < k)
    (c Y : ℝ) (hY : Y = 2 * Real.pi / ((k:ℝ) * x))
    (hc : c = (r:ℝ)/(k:ℝ) - 1/2) (n : ℤ) :
    jacobiTheta₂_term n
        ((c : ℂ) - Complex.I * (Real.pi / ((k : ℝ) * x)))
        (Complex.I * (Y : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (c : ℂ)) *
        ((Real.exp (-(Real.pi * Y * ((n : ℝ)^2 - n))) : ℝ) : ℂ) := by
  subst hY
  rw [jacobiTheta₂_term, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (-2 * (Real.pi : ℂ) ^ 2 * (n : ℂ) / ((k : ℂ) * (x : ℂ)) +
      (Real.pi : ℂ) * (n : ℂ) ^ 2 * (2 * (Real.pi : ℂ) / ((k : ℂ) * (x : ℂ)))) * Complex.I_sq

/-- The Gaussian majorant for the dual theta limit is summable. -/
lemma dual_bound_summable :
    Summable (fun n : ℤ => if n = 0 ∨ n = 1 then 1 else Real.exp (-(Real.pi * ((n:ℝ)^2 - n)))) := by
  have hM : Summable (fun n : ℤ => 2 * Real.exp (-Real.pi * ((n.natAbs : ℝ) - 1))) := by
    have hr : Real.exp (-Real.pi) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith [Real.pi_pos]
    have hgeo : Summable (fun n : ℕ => (Real.exp (-Real.pi)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hr
    have h1 : Summable (fun n : ℕ => 2 * Real.exp (-Real.pi * ((((n:ℤ).natAbs : ℝ)) - 1))) := by
      have heq : (fun n : ℕ => 2 * Real.exp (-Real.pi * ((((n:ℤ).natAbs : ℝ)) - 1))) =
          fun n : ℕ => (2 * Real.exp Real.pi) * (Real.exp (-Real.pi)) ^ n := by
        funext n
        rw [Int.natAbs_natCast]
        rw [show -Real.pi * ((n:ℝ) - 1) = Real.pi + (n:ℝ) * (-Real.pi) by ring,
          Real.exp_add, Real.exp_nat_mul]
        ring
      rw [heq]
      exact hgeo.mul_left _
    have h2 : Summable (fun n : ℕ => 2 * Real.exp (-Real.pi * (((-(n:ℤ)).natAbs : ℝ) - 1))) := by
      simpa [Int.natAbs_neg] using h1
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨h1, h2⟩
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hM
  · split <;> positivity
  · by_cases h : n = 0 ∨ n = 1
    · rw [if_pos h]
      have hn : (n.natAbs : ℝ) ≤ 1 := by
        rcases h with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      have hexp : 1 ≤ Real.exp (-Real.pi * ((n.natAbs:ℝ) - 1)) := by
        apply Real.one_le_exp
        have : (n.natAbs : ℝ) - 1 ≤ 0 := by linarith
        nlinarith [Real.pi_pos]
      linarith
    · rw [if_neg h]
      have hnat : (n.natAbs : ℝ) ≤ (n:ℝ)^2 - n := by
        rcases le_or_gt n 0 with hnn | hnp
        · have hnn0 : n ≤ -1 := by omega
          have hnR : (n:ℝ) ≤ 0 := by exact_mod_cast hnn
          have hnat' : (n.natAbs : ℝ) = -(n:ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos hnR]
          rw [hnat']
          have : (n:ℝ) ≤ -1 := by exact_mod_cast hnn0
          nlinarith [sq_nonneg ((n:ℝ) - 1)]
        · have hnge : 2 ≤ n := by omega
          have hnR : (0:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnp.le
          have hnat' : (n.natAbs : ℝ) = (n:ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hnR]
          rw [hnat']
          have : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hnge
          nlinarith [sq_nonneg ((n:ℝ) - 1)]
      have hle : Real.exp (-(Real.pi * ((n:ℝ)^2 - n))) ≤ Real.exp (-Real.pi * ((n.natAbs:ℝ) - 1)) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos]
      have hpos : 0 < Real.exp (-Real.pi * ((n.natAbs:ℝ) - 1)) := Real.exp_pos _
      linarith

/-- T6: the dual theta function tends to `1 - ζ^r`. -/
lemma tendsto_dual_theta (hk : 3 < k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    Filter.Tendsto (fun x : ℝ =>
      jacobiTheta₂ (((r : ℝ)/(k : ℝ) - 1/2 - Complex.I * (Real.pi / ((k : ℝ) * x)) : ℂ))
        (Complex.I * ((2 * Real.pi / ((k : ℝ) * x)) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (k : ℂ)))) := by
  have hkpos : 0 < k := by omega
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hkpos
  have hkne : (k:ℝ) ≠ 0 := ne_of_gt hkR
  have hk0 : (k:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hkpos)
  set Y : ℝ → ℝ := fun x => 2 * Real.pi / ((k:ℝ) * x) with hYdef
  set c : ℝ := (r:ℝ)/(k:ℝ) - 1/2 with hcdef
  -- `Y x → atTop` as `x → 0⁺`.
  have hY_atTop : Tendsto Y (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hinv : Tendsto (fun x : ℝ => 1/x) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun x : ℝ => (2*Real.pi/(k:ℝ)) * (1/x))
        (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.const_mul_atTop (by positivity) hinv
    have heq : (fun x : ℝ => (2*Real.pi/(k:ℝ)) * (1/x)) = Y := by
      funext x
      rw [hYdef]
      by_cases hx : x = 0
      · simp [hx]
      · field_simp [hkne, hx]
    rwa [heq] at hmul
  -- `n² - n > 0` for `n ∉ {0,1}`.
  have hdpos : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → 0 < (n:ℝ)^2 - n := by
    intro n hn0 hn1
    have hnle : n ≤ -1 ∨ 2 ≤ n := by omega
    rcases hnle with h | h
    · have : (n:ℝ) ≤ -1 := by exact_mod_cast h
      nlinarith
    · have : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
      nlinarith
  -- Pointwise limits of the summands.
  have hpoint : ∀ n : ℤ, Tendsto (fun x : ℝ =>
      jacobiTheta₂_term n ((c:ℂ) - Complex.I * (Real.pi / ((k:ℝ) * x))) (Complex.I * (Y x : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (if n = 0 then 1 else if n = 1 then Complex.exp (2*Real.pi*Complex.I*(c:ℂ)) else 0)) := by
    intro n
    by_cases hn0 : n = 0
    · subst n
      have hgoal : Tendsto (fun x : ℝ =>
          jacobiTheta₂_term 0 ((c:ℂ) - Complex.I * (Real.pi / ((k:ℝ) * x))) (Complex.I * (Y x : ℂ)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1:ℂ)) := by
        have hconst : Tendsto (fun _ : ℝ => (1:ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := tendsto_const_nhds
        refine Filter.Tendsto.congr' ?_ hconst
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [jacobiTheta₂_term]
      simpa using hgoal
    · by_cases hn1 : n = 1
      · subst n
        have hgoal : Tendsto (fun x : ℝ =>
            jacobiTheta₂_term 1 ((c:ℂ) - Complex.I * (Real.pi / ((k:ℝ) * x))) (Complex.I * (Y x : ℂ)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (2*Real.pi*Complex.I*(c:ℂ)))) := by
          have hconst : Tendsto (fun _ : ℝ => Complex.exp (2*Real.pi*Complex.I*(c:ℂ)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (2*Real.pi*Complex.I*(c:ℂ)))) :=
            tendsto_const_nhds
          refine Filter.Tendsto.congr' ?_ hconst
          filter_upwards [self_mem_nhdsWithin] with x hx
          rw [dual_theta_term k r x hx hk c (Y x) (by rw [hYdef]) hcdef (1:ℤ)]
          simp
        simpa using hgoal
      · have hgoal : Tendsto (fun x : ℝ =>
            jacobiTheta₂_term n ((c:ℂ) - Complex.I * (Real.pi / ((k:ℝ) * x))) (Complex.I * (Y x : ℂ)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hd : 0 < (n:ℝ)^2 - n := hdpos n hn0 hn1
          have hreal : Tendsto (fun x : ℝ => Real.exp (-(Real.pi * Y x * ((n:ℝ)^2 - n))))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have harg : Tendsto (fun x : ℝ => (Real.pi * ((n:ℝ)^2 - n)) * Y x)
                (nhdsWithin 0 (Set.Ioi 0)) atTop :=
              Tendsto.const_mul_atTop (by positivity) hY_atTop
            have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
            have heq : ((fun x : ℝ => Real.exp (-x)) ∘ fun x : ℝ => (Real.pi * ((n:ℝ)^2 - n)) * Y x) =
                fun x : ℝ => Real.exp (-(Real.pi * Y x * ((n:ℝ)^2 - n))) := by
              funext x
              simp only [Function.comp_apply]
              congr 1
              ring
            rwa [heq] at h
          have hcomplex : Tendsto (fun x : ℝ =>
              ((Real.exp (-(Real.pi * Y x * ((n:ℝ)^2 - n))) : ℝ) : ℂ))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            (Complex.continuous_ofReal.tendsto 0).comp hreal
          have hphase : Tendsto (fun _ : ℝ => Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(c:ℂ)))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(c:ℂ)))) :=
            tendsto_const_nhds
          have hprod := hphase.mul hcomplex
          have hprod0 : Tendsto (fun x : ℝ => Complex.exp (2*Real.pi*Complex.I*(n:ℂ)*(c:ℂ)) *
              ((Real.exp (-(Real.pi * Y x * ((n:ℝ)^2 - n))) : ℝ) : ℂ))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            simpa using hprod
          refine Filter.Tendsto.congr' ?_ hprod0
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact (dual_theta_term k r x hx hk c (Y x) (by rw [hYdef]) hcdef n).symm
        simpa [hn0, hn1] using hgoal
  -- Norm of the summands.
  have hnorm_eq : ∀ x : ℝ, x ∈ Set.Ioi 0 → ∀ n : ℤ,
      ‖jacobiTheta₂_term n ((c:ℂ) - Complex.I * (Real.pi / ((k:ℝ) * x))) (Complex.I * (Y x : ℂ))‖ =
        Real.exp (-(Real.pi * Y x * ((n:ℝ)^2 - n))) := by
    intro x hx n
    rw [dual_theta_term k r x hx hk c (Y x) (by rw [hYdef]) hcdef n]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have hre : (2 * Real.pi * Complex.I * (n:ℂ) * (c:ℂ)).re = 0 := by
      push_cast
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero, one_mul]
  -- The dominating bound.
  have hY_ge_one : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), (1:ℝ) ≤ Y x :=
    hY_atTop.eventually (eventually_ge_atTop 1)
  have hbound : ∀ᶠ x : ℝ in nhdsWithin (0:ℝ) (Set.Ioi 0), ∀ n : ℤ,
      ‖jacobiTheta₂_term n ((c:ℂ) - Complex.I * (Real.pi / ((k:ℝ) * x))) (Complex.I * (Y x : ℂ))‖ ≤
        (if n = 0 ∨ n = 1 then 1 else Real.exp (-(Real.pi * ((n:ℝ)^2 - n)))) := by
    filter_upwards [hY_ge_one, self_mem_nhdsWithin] with x hY1 hx
    intro n
    rw [hnorm_eq x hx n]
    by_cases hn : n = 0 ∨ n = 1
    · rw [if_pos hn]
      rcases hn with rfl | rfl <;> simp
    · rw [if_neg hn]
      have hd : 0 < (n:ℝ)^2 - n := hdpos n (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))
      apply Real.exp_le_exp.mpr
      have hmul : 0 ≤ Real.pi * ((n:ℝ)^2 - n) * (Y x - 1) :=
        mul_nonneg (mul_nonneg Real.pi_pos.le hd.le) (by linarith)
      nlinarith [hmul]
  -- Tannery.
  have hT := tendsto_tsum_of_dominated_convergence
    (f := fun (x : ℝ) (n : ℤ) => jacobiTheta₂_term n ((c:ℂ) - Complex.I * (Real.pi / ((k:ℝ) * x))) (Complex.I * (Y x : ℂ)))
    (g := fun n => if n = 0 then 1 else if n = 1 then Complex.exp (2*Real.pi*Complex.I*(c:ℂ)) else 0)
    (bound := fun n => if n = 0 ∨ n = 1 then 1 else Real.exp (-(Real.pi * ((n:ℝ)^2 - n))))
    dual_bound_summable hpoint hbound
  -- The sum of the pointwise limits.
  have hgsum : (∑' n : ℤ, (if n = 0 then 1 else if n = 1 then Complex.exp (2*Real.pi*Complex.I*(c:ℂ)) else 0)) =
      1 + Complex.exp (2*Real.pi*Complex.I*(c:ℂ)) := by
    have h0 : HasSum (fun n : ℤ => if n = 0 then (1:ℂ) else 0) 1 := by
      simpa using hasSum_single (0:ℤ) (f := fun n : ℤ => if n = 0 then (1:ℂ) else 0)
        (by intro b hb; simp [hb])
    have h1 : HasSum (fun n : ℤ => if n = 1 then Complex.exp (2*Real.pi*Complex.I*(c:ℂ)) else 0)
        (Complex.exp (2*Real.pi*Complex.I*(c:ℂ))) := by
      simpa using hasSum_single (1:ℤ) (f := fun n : ℤ => if n = 1 then Complex.exp (2*Real.pi*Complex.I*(c:ℂ)) else 0)
        (by intro b hb; simp [hb])
    have hsum := h0.add h1
    rw [← hsum.tsum_eq]
    apply tsum_congr
    intro n
    by_cases hn0 : n = 0
    · subst n; simp
    · by_cases hn1 : n = 1
      · subst n; simp [hn0]
      · simp [hn0, hn1]
  -- Turn the tsum back into `jacobiTheta₂`.
  have hT' : Tendsto (fun x : ℝ => jacobiTheta₂ ((c:ℂ) - Complex.I * (Real.pi / ((k:ℝ) * x))) (Complex.I * (Y x : ℂ)))
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (1 + Complex.exp (2*Real.pi*Complex.I*(c:ℂ)))) := by
    rw [← hgsum]
    exact hT
  -- `1 + exp(2πic) = 1 - exp(2πir/k)`.
  have hphase : 1 + Complex.exp (2*Real.pi*Complex.I*(c:ℂ)) =
      1 - Complex.exp (2*Real.pi*Complex.I*(r:ℂ)/(k:ℂ)) := by
    have h : 2*Real.pi*Complex.I*(c:ℂ) =
        (2*Real.pi*Complex.I*(r:ℂ)/(k:ℂ)) + (-(Real.pi*Complex.I)) := by
      rw [hcdef]; push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    ring
  rw [← hphase]
  have hT'' : Tendsto (fun x : ℝ => jacobiTheta₂
      (((r : ℝ)/(k : ℝ) - 1/2 - Complex.I * (Real.pi / ((k : ℝ) * x)) : ℂ))
      (Complex.I * ((2 * Real.pi / ((k : ℝ) * x)) : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + Complex.exp (2*Real.pi*Complex.I*(c:ℂ)))) := by
    refine Filter.Tendsto.congr' ?_ hT'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hcdef, hYdef]
    push_cast
    rfl
  exact hT''

/-- T7: the phase factor times `1 - ζ^r` equals `2 sin(πr/k)`. -/
lemma phase_eq (hk : 3 < k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    Complex.exp (-Complex.I * Real.pi * ((r : ℝ)/(k : ℝ) - 1/2)) *
      (1 - Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (k : ℂ))) =
      ((2 * Real.sin (Real.pi * (r : ℝ) / (k : ℝ)) : ℝ) : ℂ) := by
  set θ : ℝ := Real.pi * (r : ℝ) / (k : ℝ) with hθ
  have hA : -Complex.I * Real.pi * ((r : ℝ)/(k : ℝ) - 1/2) =
      ((Real.pi/2 : ℝ) : ℂ) * Complex.I + (-((θ:ℂ) * Complex.I)) := by
    rw [hθ]; push_cast; ring
  have hB : 2 * Real.pi * Complex.I * (r : ℂ) / (k : ℂ) =
      (θ:ℂ) * Complex.I + (θ:ℂ) * Complex.I := by
    rw [hθ]; push_cast; ring
  have hI : Complex.exp (((Real.pi/2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp1 : Complex.exp (-Complex.I * Real.pi * ((r : ℝ)/(k : ℝ) - 1/2)) =
      Complex.I * Complex.exp (-((θ:ℂ) * Complex.I)) := by
    rw [hA, Complex.exp_add, hI]
  have hexp2 : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (r:ℂ) / (k:ℂ)) =
      Complex.exp ((θ:ℂ) * Complex.I) * Complex.exp ((θ:ℂ) * Complex.I) := by
    rw [hB, Complex.exp_add]
  have hsin : ((2 * Real.sin θ : ℝ) : ℂ) =
      (Complex.exp (-((θ:ℂ) * Complex.I)) - Complex.exp ((θ:ℂ) * Complex.I)) * Complex.I := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.two_sin]
    simp only [neg_mul]
  rw [hexp1, hexp2, hsin]
  have hab : Complex.exp (-((θ:ℂ) * Complex.I)) * Complex.exp ((θ:ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    ring_nf
    simp
  linear_combination (-(Complex.I * Complex.exp ((θ:ℂ) * Complex.I))) * hab

/-- The modulus of `1 - ζ^r` equals `2 sin(πr/k)`. -/
lemma norm_one_sub_exp (hk : 3 < k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (k : ℂ))‖ =
      2 * Real.sin (Real.pi * (r : ℝ) / (k : ℝ)) := by
  have h := congrArg norm (phase_eq hk hr1 hrk)
  rw [norm_mul] at h
  have hphase : ‖Complex.exp (-Complex.I * Real.pi * ((r : ℝ)/(k : ℝ) - 1/2))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-Complex.I * Real.pi * ((r : ℝ)/(k : ℝ) - 1/2) : ℂ).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  rw [hphase, one_mul] at h
  have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hrR : (0:ℝ) < (r:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hr1)
  have hpos : 0 < 2 * Real.sin (Real.pi * (r : ℝ) / (k : ℝ)) := by
    apply mul_pos (by norm_num)
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos (mul_pos Real.pi_pos hrR) hkR
    · have hlt : (r:ℝ) / (k:ℝ) < 1 := by
        rw [div_lt_one hkR]
        exact_mod_cast (by omega : r < k)
      calc
        Real.pi * (r:ℝ) / (k:ℝ) = Real.pi * ((r:ℝ) / (k:ℝ)) := by ring
        _ < Real.pi * 1 := mul_lt_mul_of_pos_left hlt Real.pi_pos
        _ = Real.pi := by ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]

/-- The master identity: `P_r · P_{k-r} · P_k` is a Gaussian times the dual theta. -/
lemma master_identity (x : ℝ) (hx : 0 < x) (hk : 3 < k)
    (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) :
    ch07Poch k r x * ch07Poch k (k-r) x * ch07Poch k k x =
      Real.sqrt (2 * Real.pi / ((k:ℝ) * x)) *
        Real.exp (-Real.pi^2 / (2 * (k:ℝ) * x)) *
        Real.exp (((r:ℝ) - (k:ℝ)/2)^2 * x / (2 * (k:ℝ))) *
        ‖jacobiTheta₂ (((r:ℝ)/(k:ℝ) - 1/2 - Complex.I * (Real.pi / ((k:ℝ) * x)) : ℂ))
          (Complex.I * ((2 * Real.pi / ((k:ℝ) * x)) : ℂ))‖ := by
  have hkpos : 0 < k := by omega
  have hrpos : 0 < r := by omega
  have hkrpos : 0 < k - r := by omega
  have hPr : 0 < ch07Poch k r x := ch07Poch_pos x hx hkpos hrpos
  have hPkr : 0 < ch07Poch k (k-r) x := ch07Poch_pos x hx hkpos hkrpos
  have hPk : 0 < ch07Poch k k x := ch07Poch_pos x hx hkpos (by omega)
  have h1 : (ch07Poch k r x * ch07Poch k (k-r) x * ch07Poch k k x : ℂ) =
      RNotes.ramanujanTheta (-(((Real.exp (-x) : ℝ) : ℂ) ^ r))
        (-(((Real.exp (-x) : ℝ) : ℂ) ^ (k - r))) :=
    triple_product x hx hk hr1 hrk
  have h2 : RNotes.ramanujanTheta (-(((Real.exp (-x) : ℝ) : ℂ) ^ r))
        (-(((Real.exp (-x) : ℝ) : ℂ) ^ (k - r))) =
      jacobiTheta₂ (1/2 + Complex.I * (((r : ℝ) - (k : ℝ)/2) * x / (2 * Real.pi)))
        (Complex.I * (((k : ℝ) * x) / (2 * Real.pi))) :=
    theta_eq_jacobi x hx hk hr1 hrk
  have h3 := theta_functional x hx hk hr1 hrk
  have hcomb : (ch07Poch k r x * ch07Poch k (k-r) x * ch07Poch k k x : ℂ) =
      ((Real.sqrt (2 * Real.pi / ((k:ℝ) * x)) *
          Real.exp (-Real.pi^2 / (2 * (k:ℝ) * x)) *
          Real.exp (((r:ℝ) - (k:ℝ)/2)^2 * x / (2 * (k:ℝ))) : ℝ) : ℂ) *
        Complex.exp ((-Complex.I * Real.pi * ((r:ℝ)/(k:ℝ) - 1/2) : ℂ)) *
        jacobiTheta₂ (((r : ℝ)/(k : ℝ) - 1/2 - Complex.I * (Real.pi / ((k : ℝ) * x)) : ℂ))
          (Complex.I * ((2 * Real.pi / ((k : ℝ) * x)) : ℂ)) := by
    rw [h1, h2, h3]
    push_cast
    ring
  have hzre : (-Complex.I * Real.pi * ((r : ℝ)/(k : ℝ) - 1/2) : ℂ).re = 0 := by
    simp [Complex.mul_re]
  have hnorm := congrArg norm hcomb
  have hleft : ‖(ch07Poch k r x : ℂ) * (ch07Poch k (k-r) x : ℂ) *
      (ch07Poch k k x : ℂ)‖ =
      ch07Poch k r x * ch07Poch k (k-r) x * ch07Poch k k x := by
    simp only [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hPr, abs_of_pos hPkr, abs_of_pos hPk]
  have hright :
      ‖((Real.sqrt (2 * Real.pi / ((k:ℝ) * x)) *
          Real.exp (-Real.pi^2 / (2 * (k:ℝ) * x)) *
          Real.exp (((r:ℝ) - (k:ℝ)/2)^2 * x / (2 * (k:ℝ))) : ℝ) : ℂ) *
        Complex.exp ((-Complex.I * Real.pi * ((r:ℝ)/(k:ℝ) - 1/2) : ℂ)) *
        jacobiTheta₂ (((r : ℝ)/(k : ℝ) - 1/2 - Complex.I * (Real.pi / ((k : ℝ) * x)) : ℂ))
          (Complex.I * ((2 * Real.pi / ((k : ℝ) * x)) : ℂ))‖ =
      Real.sqrt (2 * Real.pi / ((k:ℝ) * x)) *
        Real.exp (-Real.pi^2 / (2 * (k:ℝ) * x)) *
        Real.exp (((r:ℝ) - (k:ℝ)/2)^2 * x / (2 * (k:ℝ))) *
        ‖jacobiTheta₂ (((r : ℝ)/(k : ℝ) - 1/2 - Complex.I * (Real.pi / ((k : ℝ) * x)) : ℂ))
          (Complex.I * ((2 * Real.pi / ((k : ℝ) * x)) : ℂ))‖ := by
    have hApos : 0 < Real.sqrt (2 * Real.pi / ((k:ℝ) * x)) *
        Real.exp (-Real.pi^2 / (2 * (k:ℝ) * x)) *
        Real.exp (((r:ℝ) - (k:ℝ)/2)^2 * x / (2 * (k:ℝ))) := by
      apply mul_pos
      · apply mul_pos
        · apply Real.sqrt_pos.mpr
          exact div_pos (mul_pos (by norm_num) Real.pi_pos)
            (mul_pos (by exact_mod_cast hkpos) hx)
        · exact Real.exp_pos _
      · exact Real.exp_pos _
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hApos.le,
      Complex.norm_exp, hzre, Real.exp_zero, mul_one]
  rw [hleft, hright] at hnorm
  exact hnorm

/-- T8: the ratio tends to one. -/
lemma ratio_tendsto (hk : 3 < k) (hprim : ch07Primitive k χ) (heven : χ (k - 1) = 1) :
    Filter.Tendsto (fun x : ℝ => ch07Product k χ x / ch07EvenModel k χ x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hkpos : 0 < k := by omega
  haveI : NeZero k := ⟨by omega⟩
  have hsumχ : (∑ r ∈ Finset.Icc 1 (k - 1), χ r) = 0 :=
    ch07_sum_zero (by omega) hprim
  -- The dual theta argument, its limit, and the normalizing factor.
  let w : ℕ → ℝ → ℂ := fun r x =>
    ((r : ℝ)/(k : ℝ) - 1/2 - Complex.I * (Real.pi / ((k : ℝ) * x)) : ℂ)
  let τ' : ℕ → ℝ → ℂ := fun r x =>
    Complex.I * ((2 * Real.pi / ((k : ℝ) * x)) : ℂ)
  let D : ℕ → ℝ → ℝ := fun r x =>
    ‖jacobiTheta₂ (w r x) (τ' r x)‖ / (2 * Real.sin (Real.pi * (r:ℝ)/(k:ℝ)))
  -- Each `D r` tends to `1` as `x → 0⁺`.
  have hD : ∀ r ∈ Finset.Icc 1 (k - 1),
      Tendsto (fun x : ℝ => D r x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
    have hθ := tendsto_dual_theta (k := k) (r := r) hk hr1 hrk
    have hnorm : Tendsto (fun x : ℝ => ‖jacobiTheta₂ (w r x) (τ' r x)‖)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ‖(1:ℂ) - Complex.exp (2*Real.pi*Complex.I*(r:ℂ)/(k:ℂ))‖) := by
      refine Filter.Tendsto.congr' ?_ ((continuous_norm.tendsto _).comp hθ)
      filter_upwards with x
      simp only [Function.comp_apply, w, τ']
    have hbpos : 0 < 2 * Real.sin (Real.pi * (r:ℝ)/(k:ℝ)) := by
      apply mul_pos (by norm_num)
      apply Real.sin_pos_of_pos_of_lt_pi
      · have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hkpos
        have hrR : (0:ℝ) < (r:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hr1)
        exact div_pos (mul_pos Real.pi_pos hrR) hkR
      · have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hkpos
        have hlt : (r:ℝ) / (k:ℝ) < 1 := by
          rw [div_lt_one hkR]
          exact_mod_cast (by omega : r < k)
        have hmul := mul_lt_mul_of_pos_left hlt Real.pi_pos
        calc Real.pi * (r:ℝ) / (k:ℝ) = Real.pi * ((r:ℝ)/(k:ℝ)) := by ring
          _ < Real.pi * 1 := hmul
          _ = Real.pi := by ring
    have hb : ‖(1:ℂ) - Complex.exp (2*Real.pi*Complex.I*(r:ℂ)/(k:ℂ))‖ =
        2 * Real.sin (Real.pi * (r:ℝ)/(k:ℝ)) := norm_one_sub_exp hk hr1 hrk
    rw [hb] at hnorm
    have h := hnorm.div_const (2 * Real.sin (Real.pi * (r:ℝ)/(k:ℝ)))
    simpa [D, div_self hbpos.ne'] using h
  -- The exact identity: the ratio is the product of the `D r`.
  have hident : ∀ x : ℝ, 0 < x → ch07Product k χ x / ch07EvenModel k χ x =
      ∏ r ∈ Finset.Icc 1 (k - 1), (D r x) ^ (-χ r / 2) := by
    intro x hx
    have hkR : (0:ℝ) < (k:ℝ) := by exact_mod_cast hkpos
    have hPpos : ∀ r ∈ Finset.Icc 1 (k-1), 0 < ch07Poch k r x := by
      intro r hr
      exact ch07Poch_pos x hx hkpos (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hr).1)
    have hpk : 0 < ch07Poch k k x := ch07Poch_pos x hx hkpos (by omega)
    have hbpos : ∀ r ∈ Finset.Icc 1 (k-1), 0 < 2 * Real.sin (Real.pi * (r:ℝ)/(k:ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
      apply mul_pos (by norm_num)
      apply Real.sin_pos_of_pos_of_lt_pi
      · have hrR : (0:ℝ) < (r:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hr1)
        exact div_pos (mul_pos Real.pi_pos hrR) hkR
      · have hlt : (r:ℝ) / (k:ℝ) < 1 := by
          rw [div_lt_one hkR]
          exact_mod_cast (by omega : r < k)
        have hmul := mul_lt_mul_of_pos_left hlt Real.pi_pos
        calc Real.pi * (r:ℝ) / (k:ℝ) = Real.pi * ((r:ℝ)/(k:ℝ)) := by ring
          _ < Real.pi * 1 := hmul
          _ = Real.pi := by ring
    have hkr : ∀ r ∈ Finset.Icc 1 (k-1), k - r ∈ Finset.Icc 1 (k-1) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrk : r ≤ k - 1 := (Finset.mem_Icc.mp hr).2
      simp only [Finset.mem_Icc]; omega
    let A : ℝ := Real.sqrt (2 * Real.pi / ((k:ℝ) * x))
    let E : ℝ := Real.exp (-Real.pi^2 / (2 * (k:ℝ) * x))
    let B : ℕ → ℝ := fun r => Real.exp (((r:ℝ) - (k:ℝ)/2)^2 * x / (2 * (k:ℝ)))
    let d : ℕ → ℝ := fun r => ‖jacobiTheta₂ (w r x) (τ' r x)‖
    let b : ℕ → ℝ := fun r => 2 * Real.sin (Real.pi * (r:ℝ)/(k:ℝ))
    let pk : ℝ := ch07Poch k k x
    have hA : 0 < A := by
      dsimp [A]
      apply Real.sqrt_pos.mpr
      exact div_pos (mul_pos (by norm_num) Real.pi_pos)
        (mul_pos (by exact_mod_cast hkpos) hx)
    have hE : 0 < E := by dsimp [E]; exact Real.exp_pos _
    have hB : ∀ r, 0 < B r := by intro r; dsimp [B]; exact Real.exp_pos _
    have hd : ∀ r ∈ Finset.Icc 1 (k-1), 0 < d r := by
      intro r hr
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hrk := (Finset.mem_Icc.mp hr).2
      have hm := master_identity x hx hk hr1 hrk
      have hm' : ch07Poch k r x * ch07Poch k (k-r) x * ch07Poch k k x = A * E * B r * d r := by
        simpa [A, E, B, d, w, τ'] using hm
      have hprod : 0 < A * E * B r := mul_pos (mul_pos hA hE) (hB r)
      have hkr : k - r ∈ Finset.Icc 1 (k-1) := by
        simp only [Finset.mem_Icc]; omega
      have hleft : 0 < ch07Poch k r x * ch07Poch k (k-r) x * ch07Poch k k x :=
        mul_pos (mul_pos (hPpos r hr) (hPpos (k-r) hkr)) hpk
      rw [hm'] at hleft
      exact pos_of_mul_pos_right hleft hprod.le
    have hb : ∀ r ∈ Finset.Icc 1 (k-1), b r =
        ‖(1:ℂ) - Complex.exp (2*Real.pi*Complex.I*(r:ℂ)/(k:ℂ))‖ := by
      intro r hr
      have h := norm_one_sub_exp hk (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2
      dsimp [b]; rw [h]
    have hDpos : ∀ r ∈ Finset.Icc 1 (k-1), 0 < D r x := by
      intro r hr
      rw [show D r x = d r / b r from rfl]
      exact div_pos (hd r hr) (hbpos r hr)
    have ha : ∀ r ∈ Finset.Icc 1 (k-1),
        ch07Poch k r x * ch07Poch k (k-r) x = A * E * B r * d r / pk := by
      intro r hr
      have hr1 := (Finset.mem_Icc.mp hr).1
      have hrk := (Finset.mem_Icc.mp hr).2
      have hm := master_identity x hx hk hr1 hrk
      have hm' : ch07Poch k r x * ch07Poch k (k-r) x * ch07Poch k k x = A * E * B r * d r := by
        simpa [A, E, B, d, w, τ'] using hm
      rw [← hm']
      simp only [pk]
      rw [mul_div_cancel_right₀ (ch07Poch k r x * ch07Poch k (k-r) x) (ne_of_gt hpk)]
    have hS1 : (∑ r ∈ Finset.Icc 1 (k-1), χ r * (r:ℝ)) = 0 := by
      have hreindex : (∑ r ∈ Finset.Icc 1 (k-1), χ r * (r:ℝ)) =
          ∑ r ∈ Finset.Icc 1 (k-1), χ r * ((k - r : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
        · intro r hr
          exact hkr r hr
        · intro r1 hr1 r2 hr2 h
          have h1 := (Finset.mem_Icc.mp hr1)
          have h2 := (Finset.mem_Icc.mp hr2)
          omega
        · intro b hb
          refine ⟨k - b, hkr b hb, ?_⟩
          have h1 := (Finset.mem_Icc.mp hb)
          omega
        · intro r hr
          rw [ch07_neg_even (by omega) hprim heven (by
            have := (Finset.mem_Icc.mp hr).2; omega)]
          rw [show k - (k - r) = r by
            have := (Finset.mem_Icc.mp hr).2; omega]
      have hsplit : (∑ r ∈ Finset.Icc 1 (k-1), χ r * ((k - r : ℕ) : ℝ)) =
          (k:ℝ) * (∑ r ∈ Finset.Icc 1 (k-1), χ r) -
            ∑ r ∈ Finset.Icc 1 (k-1), χ r * (r:ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        have hrk : r ≤ k := by
          have := (Finset.mem_Icc.mp hr).2; omega
        rw [Nat.cast_sub hrk]
        ring
      have h1 : (∑ r ∈ Finset.Icc 1 (k-1), χ r * (r:ℝ)) =
          (k:ℝ) * (∑ r ∈ Finset.Icc 1 (k-1), χ r) -
            ∑ r ∈ Finset.Icc 1 (k-1), χ r * (r:ℝ) :=
        hreindex.trans hsplit
      rw [hsumχ, mul_zero] at h1
      linarith
    have hS2 : (∑ r ∈ Finset.Icc 1 (k-1), χ r * ((r:ℝ)-(k:ℝ)/2)^2) = ch07Moment k χ 2 := by
      have hexpand : ∀ r : ℕ, χ r * ((r:ℝ) - (k:ℝ)/2)^2 =
          χ r * (r:ℝ)^2 - (k:ℝ) * (χ r * (r:ℝ)) + ((k:ℝ)^2/4) * χ r := by
        intro r; ring
      rw [Finset.sum_congr rfl (fun r hr => hexpand r)]
      unfold ch07Moment
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hS1, hsumχ]
      ring
    have hlog : Real.log (ch07Product k χ x / ch07EvenModel k χ x) =
        Real.log (∏ r ∈ Finset.Icc 1 (k - 1), (D r x) ^ (-χ r / 2)) := by
      have hPprodpos : 0 < ch07Product k χ x := by
        unfold ch07Product
        exact Finset.prod_pos (fun r hr => Real.rpow_pos_of_pos (hPpos r hr) _)
      have hQpos : 0 < ch07EvenModel k χ x := by
        unfold ch07EvenModel
        exact mul_pos (Finset.prod_pos (fun r hr =>
          Real.rpow_pos_of_pos (by rw [← hb r hr]; exact hbpos r hr) _)) (Real.exp_pos _)
      have hlogP : Real.log (ch07Product k χ x) =
          ∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (A * E * B r * d r / pk) := by
        rw [ch07Product_pairing x hx hk hprim heven]
        rw [Real.log_prod (fun r hr => ne_of_gt (Real.rpow_pos_of_pos
          (mul_pos (hPpos r hr) (hPpos (k-r) (hkr r hr))) _))]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Real.log_rpow (mul_pos (hPpos r hr) (hPpos (k-r) (hkr r hr)))]
        rw [ha r hr]
      have hbase : ∀ r ∈ Finset.Icc 1 (k-1),
          0 < ‖(1:ℂ) - Complex.exp (2*Real.pi*Complex.I*(r:ℂ)/(k:ℂ))‖ := by
        intro r hr
        rw [← hb r hr]
        exact hbpos r hr
      have hlogQ : Real.log (ch07EvenModel k χ x) =
          (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (b r)) -
            ch07Moment k χ 2 * x / (4 * (k:ℝ)) := by
        unfold ch07EvenModel
        simp only [Real.rpow_eq_pow]
        have hprodpos : 0 < ∏ r ∈ Finset.Icc 1 (k - 1),
            ‖(1:ℂ) - Complex.exp (2*Real.pi*Complex.I*(r:ℂ)/(k:ℂ))‖ ^ (-χ r / 2) :=
          Finset.prod_pos (fun r hr => Real.rpow_pos_of_pos (hbase r hr) _)
        rw [Real.log_mul hprodpos.ne' (Real.exp_pos _).ne',
          Real.log_prod (fun r hr => (Real.rpow_pos_of_pos (hbase r hr) _).ne'),
          Real.log_exp]
        have hsum : (∑ r ∈ Finset.Icc 1 (k-1), Real.log
            (‖(1:ℂ) - Complex.exp (2*Real.pi*Complex.I*(r:ℂ)/(k:ℂ))‖ ^ (-χ r / 2))) =
            ∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (b r) := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Real.log_rpow (hbase r hr), ← hb r hr]
        rw [hsum]
        ring
      have hlogD : Real.log (∏ r ∈ Finset.Icc 1 (k - 1), (D r x) ^ (-χ r / 2)) =
          ∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (d r / b r) := by
        rw [Real.log_prod (fun r hr => (Real.rpow_pos_of_pos (hDpos r hr) _).ne')]
        apply Finset.sum_congr rfl
        intro r hr
        exact Real.log_rpow (hDpos r hr) _
      have hsum1 : (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (A * E * B r * d r / pk)) =
          (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (A * E / pk)) +
          (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (B r)) +
          (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (d r)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        have h1 : Real.log (A * E * B r * d r / pk) =
            Real.log (A * E / pk) + Real.log (B r) + Real.log (d r) := by
          rw [Real.log_div (ne_of_gt (mul_pos (mul_pos (mul_pos hA hE) (hB r)) (hd r hr)))
            (ne_of_gt hpk)]
          rw [Real.log_mul (ne_of_gt (mul_pos (mul_pos hA hE) (hB r))) (ne_of_gt (hd r hr))]
          rw [Real.log_mul (ne_of_gt (mul_pos hA hE)) (ne_of_gt (hB r))]
          rw [Real.log_div (ne_of_gt (mul_pos hA hE)) (ne_of_gt hpk)]
          rw [Real.log_mul (ne_of_gt hA) (ne_of_gt hE)]
          ring
        rw [h1]
        ring
      have hqsum : (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2)) = 0 := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib, hsumχ, neg_zero, zero_div]
      have hsum2 : (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (A * E / pk)) = 0 := by
        rw [← Finset.sum_mul, hqsum, zero_mul]
      have hlogB : ∀ r ∈ Finset.Icc 1 (k-1), Real.log (B r) =
          ((r:ℝ) - (k:ℝ)/2)^2 * x / (2 * (k:ℝ)) := by
        intro r hr
        dsimp [B]
        rw [Real.log_exp]
      have hsum3 : (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (B r)) =
          - ch07Moment k χ 2 * x / (4 * (k:ℝ)) := by
        calc
          (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (B r))
              = ∑ r ∈ Finset.Icc 1 (k-1), (-(1/2) * (x / (2*(k:ℝ)))) *
                  (χ r * ((r:ℝ) - (k:ℝ)/2)^2) := by
                apply Finset.sum_congr rfl
                intro r hr
                rw [hlogB r hr]
                ring
          _ = (-(1/2) * (x / (2*(k:ℝ)))) *
                (∑ r ∈ Finset.Icc 1 (k-1), χ r * ((r:ℝ) - (k:ℝ)/2)^2) := by
                rw [Finset.mul_sum]
          _ = - ch07Moment k χ 2 * x / (4 * (k:ℝ)) := by
                rw [hS2]
                ring
      have hsum4 : (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (d r)) =
          (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (b r)) +
          (∑ r ∈ Finset.Icc 1 (k-1), (-χ r / 2) * Real.log (d r / b r)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Real.log_div (ne_of_gt (hd r hr)) (ne_of_gt (hbpos r hr))]
        ring
      rw [Real.log_div (ne_of_gt hPprodpos) (ne_of_gt hQpos)]
      rw [hlogP, hlogQ, hlogD]
      rw [hsum1, hsum2, hsum3, hsum4]
      ring
    have hratpos : 0 < ch07Product k χ x / ch07EvenModel k χ x := by
      apply div_pos
      · unfold ch07Product
        exact Finset.prod_pos (fun r hr => Real.rpow_pos_of_pos (hPpos r hr) _)
      · unfold ch07EvenModel
        exact mul_pos (Finset.prod_pos (fun r hr =>
          Real.rpow_pos_of_pos (by rw [← hb r hr]; exact hbpos r hr) _))
          (Real.exp_pos _)
    have hRpos : 0 < ∏ r ∈ Finset.Icc 1 (k - 1), (D r x) ^ (-χ r / 2) := by
      apply Finset.prod_pos
      intro r hr
      have hDpos : 0 < D r x := by
        rw [show D r x = d r / b r from rfl]
        exact div_pos (hd r hr) (hbpos r hr)
      exact Real.rpow_pos_of_pos hDpos _
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr hratpos) (Set.mem_Ioi.mpr hRpos) hlog
  -- The product tends to `1`.
  have hlim : Tendsto (fun x : ℝ =>
      ∏ r ∈ Finset.Icc 1 (k - 1), (D r x) ^ (-χ r / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hfac : ∀ r ∈ Finset.Icc 1 (k - 1),
        Tendsto (fun x : ℝ => (D r x) ^ (-χ r / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      intro r hr
      have hcont : ContinuousAt (fun y : ℝ => y ^ (-χ r / 2)) 1 :=
        Real.continuousAt_rpow_const 1 (-χ r / 2) (Or.inl (by norm_num))
      have h := hcont.tendsto.comp (hD r hr)
      rw [Real.one_rpow] at h
      simpa only [Function.comp_def, Function.comp_apply] using h
    have hprod := tendsto_finsetProd (Finset.Icc 1 (k - 1))
      (f := fun r x => (D r x) ^ (-χ r / 2)) (a := fun _ => (1:ℝ)) hfac
    simpa using hprod
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hident x hx).symm

end RNotes.P2M.PartI.Theorem731


