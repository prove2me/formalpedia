-- Prove2me | Definitions.hex_d9.hex_40.Def_RNotesQseries_Pending_Chapter17_Hirschhorn_Mod11
-- name    : RNotesQseries_Pending_Chapter17_Hirschhorn_Mod11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:00:21.881482+00:00
-- url     : https://prove2.me/theorems/d940a202-219c-5f16-80f2-b8937c63bd98
-- title:
--   q-series library module Pending.Chapter17_Hirschhorn_Mod11 (rnote support copy)
-- statement:
--   Support module `Pending.Chapter17_Hirschhorn_Mod11` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 63 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.Chapter17_Hirschhorn_Mod11 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_5f.hex_14.Def_RNotesQseries_Chapter19_JacobiTripleSignChar
import Definitions.hex_52.hex_2f.Def_RNotesQseries_Chapter17_Mod11PerTermAnalysis
import Definitions.hex_de.hex_16.Def_RNotesQseries_Pending_Chapter17_Ramanujan5Conditional
import Definitions.hex_d5.hex_72.Def_RNotesQseries_Pending_Chapter17_Ramanujan7
import Definitions.hex_f0.hex_63.Def_RNotesQseries_Pending_JacobiCubeAnalyticToFormal
import Definitions.hex_93.hex_f3.Def_RNotesQseries_Pending_Chapter17_Hirschhorn_Combination

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 17 — Hirschhorn's elementary proof of `∀ n, 11 ∣ p(11n + 6)`

Following Hirschhorn (2014), *J. Number Theory* **139**, 205–209, and
*The Power of q* (Springer 2017) §3.5.

**Strategy** (entirely in `ZMod 11` formal power series):

1. Decompose `(qPoch ZMod 11)^3` into 11-residue parts `J_0, J_1, J_3, J_6, J_{10}`:
   By B2 (Jacobi cube identity) `(qPoch)^3 = ∑ (-1)^k (2k+1) X^{T_k}`.
   `T_k mod 11 ∈ {0, 1, 3, 6, 10}` after excluding `k ≡ 5 mod 11` (where the
   coefficient `2k+1 ≡ 0 mod 11`).
   Hence `(qPoch ZMod 11)^3 = J_0 + J_1 + J_3 + J_6 + J_10` where `J_i` keeps
   only terms with exponent `≡ i (mod 11)`.

2. Frobenius lift: `1/(qPoch ZMod 11) = (qPoch)^{21}/(qPoch)^{22}`.
   `(qPoch)^{22} = ((qPoch)^{11})^2 = (expand 11 qPoch)^2` (Frobenius).
   `(qPoch)^{21} = ((qPoch)^3)^7 = (J_0+J_1+J_3+J_6+J_{10})^7`.
   So `partitionGenFun ZMod 11 ≡ (J_0+J_1+J_3+J_6+J_{10})^7 / (expand 11 qPoch ZMod 11)^2`.

3. Extract coefficient of `X^{11n+6}` from LHS = `partitionCount (11n+6) mod 11`.
   From RHS = sum P of `J_a J_b J_c J_d J_e J_f J_g` monomials with total
   exponent ≡ 6 mod 11, divided by `(expand 11 qPoch)^2`.

4. **Key trick** (Hirschhorn): `(J_0+J_1+J_3+J_6+J_{10})^4 = ((qPoch)^3)^4 =
   (qPoch)^{12} = (qPoch)^{11} · qPoch ≡ (expand 11 qPoch) · qPoch (mod 11)`.

5. `(expand 11 qPoch) · qPoch` has non-zero coefficients only at exponents whose
   mod-11 residue is in `{pentagonal mod 11} = {0, 1, 2, 4, 5, 7}`.
   So residues `{3, 6, 8, 9, 10}` give zero coefficient.

6. Equating with LHS expansion of `(J_0+J_1+J_3+J_6+J_{10})^4`, we get 5 polynomial
   relations among `J_i`-monomials (one for each forbidden residue).

7. Hirschhorn shows the residue-6 monomial sum `P` (after the 7th-power expansion)
   is a `Z`-linear combination of these 5 relations with explicit multipliers
   `a = 7, b = 5, c = 7`.  Hence `P ≡ 0 (mod 11)`.

**This file is a SCAFFOLD with intermediate sorries**.  The structure is set
up; closing each step is concrete algebraic work but requires writing out the
30+ monomial expansion explicitly.
-/

namespace RNotesQseries
namespace Pending
namespace Hirschhorn11

open PowerSeries
open RNotesQseries.PartIV.Ch19

/-- The 11-residue section of a formal power series over `R`: keep only
coefficients at indices `≡ r (mod 11)`, set the rest to 0. -/
noncomputable def section11 (R : Type*) [CommRing R] (r : ℕ) (φ : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk (fun n => if n % 11 = r then φ.coeff n else 0)

/-- Coefficient of an 11-section. -/
@[simp] theorem coeff_section11 (R : Type*) [CommRing R] (r : ℕ) (φ : R⟦X⟧) (n : ℕ) :
    (section11 R r φ).coeff n = if n % 11 = r then φ.coeff n else 0 := by
  rw [section11, PowerSeries.coeff_mk]



/-- An 11-section is supported only on indices with the given residue:
its coefficient is 0 whenever `n % 11 ≠ r`. -/
theorem coeff_section11_of_ne (R : Type*) [CommRing R] (r : ℕ) (φ : R⟦X⟧)
    (n : ℕ) (h : n % 11 ≠ r) : (section11 R r φ).coeff n = 0 := by
  rw [coeff_section11, if_neg h]



/-- `φ` is supported on one residue class modulo 11. -/
def IsRes {R : Type*} [CommRing R] (r : ℕ) (φ : R⟦X⟧) : Prop :=
  ∀ n, n % 11 ≠ r → φ.coeff n = 0

theorem section11_add (R : Type*) [CommRing R] (r : ℕ) (φ ψ : R⟦X⟧) :
    section11 R r (φ + ψ) = section11 R r φ + section11 R r ψ := by
  ext n
  simp only [coeff_section11, map_add]
  split <;> simp



theorem section11_eq_self_of_isRes {R : Type*} [CommRing R]
    (r : ℕ) {φ : R⟦X⟧} (hφ : IsRes r φ) :
    section11 R r φ = φ := by
  ext n
  rw [coeff_section11]
  by_cases hn : n % 11 = r
  · simp [hn]
  · simp [hn, hφ n hn]

theorem section11_eq_zero_of_isRes {R : Type*} [CommRing R]
    (t r : ℕ) {φ : R⟦X⟧} (htr : t ≠ r) (hφ : IsRes r φ) :
    section11 R t φ = 0 := by
  ext n
  rw [coeff_section11]
  by_cases hn : n % 11 = t
  · have hnr : n % 11 ≠ r := by
      intro h
      exact htr (hn.symm.trans h)
    simp [hn, hφ n hnr]
  · simp [hn]

theorem isRes_section11 {R : Type*} [CommRing R] (r : ℕ) (φ : R⟦X⟧) :
    IsRes r (section11 R r φ) := by
  intro n hn
  exact coeff_section11_of_ne R r φ n hn





theorem isRes_natCast_mul {R : Type*} [CommRing R] (c r : ℕ) {φ : R⟦X⟧}
    (hφ : IsRes r φ) :
    IsRes r ((c : R⟦X⟧) * φ) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hi : i = 0
  · subst hi
    have hj : j = n := by omega
    rw [hj, hφ n hn, mul_zero]
  · have hcoeff : ((c : R⟦X⟧).coeff i) = 0 := by
      rw [show (c : R⟦X⟧) = (PowerSeries.C : R →+* R⟦X⟧) (c : R) by
        exact (map_natCast (PowerSeries.C : R →+* R⟦X⟧) c).symm]
      rw [PowerSeries.coeff_C]
      simp [hi]
    rw [hcoeff, zero_mul]

theorem isRes_mul {R : Type*} [CommRing R] {r s : ℕ} {φ ψ : R⟦X⟧}
    (hφ : IsRes r φ) (hψ : IsRes s ψ) :
    IsRes ((r + s) % 11) (φ * ψ) := by
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  by_cases hi : i % 11 = r
  · by_cases hj : j % 11 = s
    · exfalso
      apply hn
      rw [← hij, Nat.add_mod, hi, hj]
    · change φ.coeff i * ψ.coeff j = 0
      rw [hψ j hj, mul_zero]
  · change φ.coeff i * ψ.coeff j = 0
    rw [hφ i hi, zero_mul]

theorem isRes_pow {R : Type*} [CommRing R] {r : ℕ} {φ : R⟦X⟧}
    (hφ : IsRes r φ) :
    ∀ m, IsRes ((m * r) % 11) (φ ^ m)
  | 0 => by
      intro n hn
      rw [pow_zero]
      by_cases hn0 : n = 0
      · subst hn0
        simp at hn
      · rw [PowerSeries.coeff_one]
        simp [hn0]
  | m + 1 => by
      have hm := isRes_pow hφ m
      simpa [Nat.succ_mul, Nat.add_mod, Nat.mod_mod, pow_succ]
        using isRes_mul hm hφ

theorem natCast_powerSeries_zmod11_eq_mod (n : ℕ) :
    (n : PowerSeries (ZMod 11)) = ((n % 11 : ℕ) : PowerSeries (ZMod 11)) := by
  rw [show (n : PowerSeries (ZMod 11)) =
      (PowerSeries.C : ZMod 11 →+* PowerSeries (ZMod 11)) (n : ZMod 11) by
        exact (map_natCast (PowerSeries.C : ZMod 11 →+* PowerSeries (ZMod 11)) n).symm]
  rw [show ((n % 11 : ℕ) : PowerSeries (ZMod 11)) =
      (PowerSeries.C : ZMod 11 →+* PowerSeries (ZMod 11)) ((n % 11 : ℕ) : ZMod 11) by
        exact (map_natCast (PowerSeries.C : ZMod 11 →+* PowerSeries (ZMod 11)) (n % 11)).symm]
  congr 1
  conv_lhs => rw [← Nat.mod_add_div n 11]
  push_cast
  have h11 : (11 : ZMod 11) = 0 := by decide
  rw [h11]
  ring

@[simp] theorem zmod11_ps_natCast_12 : (12 : PowerSeries (ZMod 11)) = 1 := by
  change ((12 : ℕ) : PowerSeries (ZMod 11)) = (1 : PowerSeries (ZMod 11))
  rw [natCast_powerSeries_zmod11_eq_mod 12]
  norm_num

@[simp] theorem zmod11_ps_natCast_21 : (21 : PowerSeries (ZMod 11)) = 10 := by
  change ((21 : ℕ) : PowerSeries (ZMod 11)) = (10 : PowerSeries (ZMod 11))
  rw [natCast_powerSeries_zmod11_eq_mod 21]
  norm_num

@[simp] theorem zmod11_ps_natCast_24 : (24 : PowerSeries (ZMod 11)) = 2 := by
  change ((24 : ℕ) : PowerSeries (ZMod 11)) = (2 : PowerSeries (ZMod 11))
  rw [natCast_powerSeries_zmod11_eq_mod 24]
  norm_num

@[simp] theorem zmod11_ps_natCast_140 : (140 : PowerSeries (ZMod 11)) = 8 := by
  change ((140 : ℕ) : PowerSeries (ZMod 11)) = (8 : PowerSeries (ZMod 11))
  rw [natCast_powerSeries_zmod11_eq_mod 140]
  norm_num

@[simp] theorem zmod11_ps_natCast_210 : (210 : PowerSeries (ZMod 11)) = 1 := by
  change ((210 : ℕ) : PowerSeries (ZMod 11)) = (1 : PowerSeries (ZMod 11))
  rw [natCast_powerSeries_zmod11_eq_mod 210]
  norm_num

@[simp] theorem zmod11_ps_natCast_420 : (420 : PowerSeries (ZMod 11)) = 2 := by
  change ((420 : ℕ) : PowerSeries (ZMod 11)) = (2 : PowerSeries (ZMod 11))
  rw [natCast_powerSeries_zmod11_eq_mod 420]
  norm_num

@[simp] theorem zmod11_ps_natCast_630 : (630 : PowerSeries (ZMod 11)) = 3 := by
  change ((630 : ℕ) : PowerSeries (ZMod 11)) = (3 : PowerSeries (ZMod 11))
  rw [natCast_powerSeries_zmod11_eq_mod 630]
  norm_num

/-- `J_i` for `i ∈ {0, 1, 3, 6, 10}`: the 11-residue components of
`(qPoch ZMod 11)^3` whose mod-11 residue gives non-zero jacobiTripleSign mod 11. -/
noncomputable def J (i : ℕ) : (ZMod 11)⟦X⟧ :=
  section11 (ZMod 11) i ((qPochInfPS (ZMod 11))^3)

theorem isRes_J (i : ℕ) : IsRes i (J i) := by
  exact isRes_section11 i ((qPochInfPS (ZMod 11))^3)

noncomputable def JMon (a b c d e : ℕ) : (ZMod 11)⟦X⟧ :=
  ((((J 0)^a * (J 1)^b) * (J 3)^c) * (J 6)^d) * (J 10)^e

def JMonRes (a b c d e : ℕ) : ℕ :=
  (((((a * 0) % 11 + (b * 1) % 11) % 11 + (c * 3) % 11) % 11 +
      (d * 6) % 11) % 11 + (e * 10) % 11) % 11

noncomputable def JTerm (coeff a b c d e : ℕ) : (ZMod 11)⟦X⟧ :=
  (coeff : (ZMod 11)⟦X⟧) * JMon a b c d e

theorem isRes_JMon (a b c d e : ℕ) :
    IsRes (JMonRes a b c d e) (JMon a b c d e) := by
  have h0 := isRes_pow (isRes_J 0) a
  have h1 := isRes_pow (isRes_J 1) b
  have h3 := isRes_pow (isRes_J 3) c
  have h6 := isRes_pow (isRes_J 6) d
  have h10 := isRes_pow (isRes_J 10) e
  simpa [JMon, JMonRes] using
    isRes_mul (isRes_mul (isRes_mul (isRes_mul h0 h1) h3) h6) h10

theorem isRes_JTerm (coeff a b c d e : ℕ) :
    IsRes (JMonRes a b c d e) (JTerm coeff a b c d e) := by
  simpa [JTerm] using isRes_natCast_mul (R := ZMod 11) coeff
    (JMonRes a b c d e) (isRes_JMon a b c d e)

@[simp] theorem section11_JTerm (target coeff a b c d e : ℕ) :
    section11 (ZMod 11) target (JTerm coeff a b c d e) =
      if target = JMonRes a b c d e then JTerm coeff a b c d e else 0 := by
  by_cases h : target = JMonRes a b c d e
  · rw [if_pos h, h]
    exact section11_eq_self_of_isRes (JMonRes a b c d e)
      (isRes_JTerm coeff a b c d e)
  · rw [if_neg h]
    exact section11_eq_zero_of_isRes target (JMonRes a b c d e) h
      (isRes_JTerm coeff a b c d e)

noncomputable def JSum : (ZMod 11)⟦X⟧ :=
  J 0 + J 1 + J 3 + J 6 + J 10

noncomputable def H11_R3 : (ZMod 11)⟦X⟧ :=
  4*(J 0)^3*(J 3) + 2*(J 0)*(J 1)*(J 3)*(J 10) + 4*(J 0)*(J 1)^3
    + 4*(J 6)*(J 10)^3 + (J 3)*(J 6)^2*(J 10) + 6*(J 1)^2*(J 6)^2

noncomputable def H11_R6 : (ZMod 11)⟦X⟧ :=
  4*(J 0)^3*(J 6) + 6*(J 0)^2*(J 3)^2 + 2*(J 0)*(J 1)*(J 6)*(J 10)
    + 4*(J 6)^3*(J 10) + (J 1)*(J 3)^2*(J 10) + 4*(J 1)^3*(J 3)

noncomputable def H11_R8 : (ZMod 11)⟦X⟧ :=
  4*(J 0)*(J 10)^3 + 2*(J 0)*(J 3)*(J 6)*(J 10) + (J 0)*(J 1)^2*(J 6)
    + 4*(J 3)^3*(J 10) + 4*(J 1)*(J 6)^3 + 6*(J 1)^2*(J 3)^2

noncomputable def H11_R9 : (ZMod 11)⟦X⟧ :=
  6*(J 0)^2*(J 10)^2 + (J 0)^2*(J 3)*(J 6) + 4*(J 0)*(J 3)^3
    + 4*(J 1)*(J 10)^3 + 2*(J 1)*(J 3)*(J 6)*(J 10) + 4*(J 1)^3*(J 6)

noncomputable def H11_R10 : (ZMod 11)⟦X⟧ :=
  4*(J 0)^3*(J 10) + (J 0)*(J 1)*(J 10)^2 + 2*(J 0)*(J 1)*(J 3)*(J 6)
    + 6*(J 6)^2*(J 10)^2 + 4*(J 3)*(J 6)^3 + 4*(J 1)*(J 3)^3

noncomputable def H11_P : (ZMod 11)⟦X⟧ :=
  7*(J 0)^6*(J 6) + 10*(J 0)^5*(J 3)^2 + (J 0)^4*(J 1)*(J 6)*(J 10)
    + 8*(J 0)^3*(J 6)^3*(J 10) + 2*(J 0)^3*(J 1)*(J 3)^2*(J 10)
    + 8*(J 0)^3*(J 1)^3*(J 3) + 10*(J 0)^2*(J 10)^5
    + 2*(J 0)^2*(J 3)*(J 6)*(J 10)^3 + 3*(J 0)^2*(J 3)^2*(J 6)^2*(J 10)
    + 3*(J 0)^2*(J 1)^2*(J 6)*(J 10)^2 + 3*(J 0)^2*(J 1)^2*(J 3)*(J 6)^2
    + 8*(J 0)*(J 3)^3*(J 10)^3 + (J 0)*(J 3)^4*(J 6)*(J 10)
    + 2*(J 0)*(J 1)*(J 6)^3*(J 10)^2 + (J 0)*(J 1)*(J 3)*(J 6)^4
    + 3*(J 0)*(J 1)^2*(J 3)^2*(J 10)^2 + 2*(J 0)*(J 1)^2*(J 3)^3*(J 6)
    + (J 0)*(J 1)^4*(J 3)*(J 10) + 7*(J 0)*(J 1)^6
    + 10*(J 6)^5*(J 10)^2 + 7*(J 3)*(J 6)^6 + 7*(J 3)^6*(J 10)
    + 7*(J 1)*(J 10)^6 + (J 1)*(J 3)*(J 6)*(J 10)^4
    + 3*(J 1)*(J 3)^2*(J 6)^2*(J 10)^2 + 8*(J 1)*(J 3)^3*(J 6)^3
    + 10*(J 1)^2*(J 3)^5 + 8*(J 1)^3*(J 6)*(J 10)^3
    + 2*(J 1)^3*(J 3)*(J 6)^2*(J 10) + 10*(J 1)^5*(J 6)^2

set_option maxHeartbeats 4000000 in
theorem JSum_pow_four_expansion :
    JSum ^ 4 =
      JTerm 1 4 0 0 0 0 + JTerm 4 3 1 0 0 0 + JTerm 4 3 0 1 0 0 + JTerm 4 3 0 0 1 0 + JTerm 4 3 0 0 0 1
      + JTerm 6 2 2 0 0 0 + JTerm 12 2 1 1 0 0 + JTerm 12 2 1 0 1 0 + JTerm 12 2 1 0 0 1 + JTerm 6 2 0 2 0 0
      + JTerm 12 2 0 1 1 0 + JTerm 12 2 0 1 0 1 + JTerm 6 2 0 0 2 0 + JTerm 12 2 0 0 1 1 + JTerm 6 2 0 0 0 2
      + JTerm 4 1 3 0 0 0 + JTerm 12 1 2 1 0 0 + JTerm 12 1 2 0 1 0 + JTerm 12 1 2 0 0 1 + JTerm 12 1 1 2 0 0
      + JTerm 24 1 1 1 1 0 + JTerm 24 1 1 1 0 1 + JTerm 12 1 1 0 2 0 + JTerm 24 1 1 0 1 1 + JTerm 12 1 1 0 0 2
      + JTerm 4 1 0 3 0 0 + JTerm 12 1 0 2 1 0 + JTerm 12 1 0 2 0 1 + JTerm 12 1 0 1 2 0 + JTerm 24 1 0 1 1 1
      + JTerm 12 1 0 1 0 2 + JTerm 4 1 0 0 3 0 + JTerm 12 1 0 0 2 1 + JTerm 12 1 0 0 1 2 + JTerm 4 1 0 0 0 3
      + JTerm 1 0 4 0 0 0 + JTerm 4 0 3 1 0 0 + JTerm 4 0 3 0 1 0 + JTerm 4 0 3 0 0 1 + JTerm 6 0 2 2 0 0
      + JTerm 12 0 2 1 1 0 + JTerm 12 0 2 1 0 1 + JTerm 6 0 2 0 2 0 + JTerm 12 0 2 0 1 1 + JTerm 6 0 2 0 0 2
      + JTerm 4 0 1 3 0 0 + JTerm 12 0 1 2 1 0 + JTerm 12 0 1 2 0 1 + JTerm 12 0 1 1 2 0 + JTerm 24 0 1 1 1 1
      + JTerm 12 0 1 1 0 2 + JTerm 4 0 1 0 3 0 + JTerm 12 0 1 0 2 1 + JTerm 12 0 1 0 1 2 + JTerm 4 0 1 0 0 3
      + JTerm 1 0 0 4 0 0 + JTerm 4 0 0 3 1 0 + JTerm 4 0 0 3 0 1 + JTerm 6 0 0 2 2 0 + JTerm 12 0 0 2 1 1
      + JTerm 6 0 0 2 0 2 + JTerm 4 0 0 1 3 0 + JTerm 12 0 0 1 2 1 + JTerm 12 0 0 1 1 2 + JTerm 4 0 0 1 0 3
      + JTerm 1 0 0 0 4 0 + JTerm 4 0 0 0 3 1 + JTerm 6 0 0 0 2 2 + JTerm 4 0 0 0 1 3 + JTerm 1 0 0 0 0 4 := by
  simp only [JSum, JTerm, JMon]
  ring_nf

set_option maxHeartbeats 4000000 in
theorem section11_JSum_pow_four_eq_R3 :
    section11 (ZMod 11) 3 (JSum ^ 4) = H11_R3 := by
  rw [JSum_pow_four_expansion]
  simp [section11_add, JMonRes]
  simp [H11_R3, JTerm, JMon]
  ring_nf

set_option maxHeartbeats 4000000 in
theorem section11_JSum_pow_four_eq_R6 :
    section11 (ZMod 11) 6 (JSum ^ 4) = H11_R6 := by
  rw [JSum_pow_four_expansion]
  simp [section11_add, JMonRes]
  simp [H11_R6, JTerm, JMon]
  ring_nf

set_option maxHeartbeats 4000000 in
theorem section11_JSum_pow_four_eq_R8 :
    section11 (ZMod 11) 8 (JSum ^ 4) = H11_R8 := by
  rw [JSum_pow_four_expansion]
  simp [section11_add, JMonRes]
  simp [H11_R8, JTerm, JMon]
  ring_nf

set_option maxHeartbeats 4000000 in
theorem section11_JSum_pow_four_eq_R9 :
    section11 (ZMod 11) 9 (JSum ^ 4) = H11_R9 := by
  rw [JSum_pow_four_expansion]
  simp [section11_add, JMonRes]
  simp [H11_R9, JTerm, JMon]
  ring_nf

set_option maxHeartbeats 4000000 in
theorem section11_JSum_pow_four_eq_R10 :
    section11 (ZMod 11) 10 (JSum ^ 4) = H11_R10 := by
  rw [JSum_pow_four_expansion]
  simp [section11_add, JMonRes]
  simp [H11_R10, JTerm, JMon]
  ring_nf

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem JSum_pow_seven_expansion :
    JSum ^ 7 =
      JTerm 1 7 0 0 0 0 + JTerm 7 6 1 0 0 0 + JTerm 7 6 0 1 0 0 + JTerm 7 6 0 0 1 0
      + JTerm 7 6 0 0 0 1 + JTerm 21 5 2 0 0 0 + JTerm 42 5 1 1 0 0 + JTerm 42 5 1 0 1 0
      + JTerm 42 5 1 0 0 1 + JTerm 21 5 0 2 0 0 + JTerm 42 5 0 1 1 0 + JTerm 42 5 0 1 0 1
      + JTerm 21 5 0 0 2 0 + JTerm 42 5 0 0 1 1 + JTerm 21 5 0 0 0 2 + JTerm 35 4 3 0 0 0
      + JTerm 105 4 2 1 0 0 + JTerm 105 4 2 0 1 0 + JTerm 105 4 2 0 0 1 + JTerm 105 4 1 2 0 0
      + JTerm 210 4 1 1 1 0 + JTerm 210 4 1 1 0 1 + JTerm 105 4 1 0 2 0 + JTerm 210 4 1 0 1 1
      + JTerm 105 4 1 0 0 2 + JTerm 35 4 0 3 0 0 + JTerm 105 4 0 2 1 0 + JTerm 105 4 0 2 0 1
      + JTerm 105 4 0 1 2 0 + JTerm 210 4 0 1 1 1 + JTerm 105 4 0 1 0 2 + JTerm 35 4 0 0 3 0
      + JTerm 105 4 0 0 2 1 + JTerm 105 4 0 0 1 2 + JTerm 35 4 0 0 0 3 + JTerm 35 3 4 0 0 0
      + JTerm 140 3 3 1 0 0 + JTerm 140 3 3 0 1 0 + JTerm 140 3 3 0 0 1 + JTerm 210 3 2 2 0 0
      + JTerm 420 3 2 1 1 0 + JTerm 420 3 2 1 0 1 + JTerm 210 3 2 0 2 0 + JTerm 420 3 2 0 1 1
      + JTerm 210 3 2 0 0 2 + JTerm 140 3 1 3 0 0 + JTerm 420 3 1 2 1 0 + JTerm 420 3 1 2 0 1
      + JTerm 420 3 1 1 2 0 + JTerm 840 3 1 1 1 1 + JTerm 420 3 1 1 0 2 + JTerm 140 3 1 0 3 0
      + JTerm 420 3 1 0 2 1 + JTerm 420 3 1 0 1 2 + JTerm 140 3 1 0 0 3 + JTerm 35 3 0 4 0 0
      + JTerm 140 3 0 3 1 0 + JTerm 140 3 0 3 0 1 + JTerm 210 3 0 2 2 0 + JTerm 420 3 0 2 1 1
      + JTerm 210 3 0 2 0 2 + JTerm 140 3 0 1 3 0 + JTerm 420 3 0 1 2 1 + JTerm 420 3 0 1 1 2
      + JTerm 140 3 0 1 0 3 + JTerm 35 3 0 0 4 0 + JTerm 140 3 0 0 3 1 + JTerm 210 3 0 0 2 2
      + JTerm 140 3 0 0 1 3 + JTerm 35 3 0 0 0 4 + JTerm 21 2 5 0 0 0 + JTerm 105 2 4 1 0 0
      + JTerm 105 2 4 0 1 0 + JTerm 105 2 4 0 0 1 + JTerm 210 2 3 2 0 0 + JTerm 420 2 3 1 1 0
      + JTerm 420 2 3 1 0 1 + JTerm 210 2 3 0 2 0 + JTerm 420 2 3 0 1 1 + JTerm 210 2 3 0 0 2
      + JTerm 210 2 2 3 0 0 + JTerm 630 2 2 2 1 0 + JTerm 630 2 2 2 0 1 + JTerm 630 2 2 1 2 0
      + JTerm 1260 2 2 1 1 1 + JTerm 630 2 2 1 0 2 + JTerm 210 2 2 0 3 0 + JTerm 630 2 2 0 2 1
      + JTerm 630 2 2 0 1 2 + JTerm 210 2 2 0 0 3 + JTerm 105 2 1 4 0 0 + JTerm 420 2 1 3 1 0
      + JTerm 420 2 1 3 0 1 + JTerm 630 2 1 2 2 0 + JTerm 1260 2 1 2 1 1 + JTerm 630 2 1 2 0 2
      + JTerm 420 2 1 1 3 0 + JTerm 1260 2 1 1 2 1 + JTerm 1260 2 1 1 1 2 + JTerm 420 2 1 1 0 3
      + JTerm 105 2 1 0 4 0 + JTerm 420 2 1 0 3 1 + JTerm 630 2 1 0 2 2 + JTerm 420 2 1 0 1 3
      + JTerm 105 2 1 0 0 4 + JTerm 21 2 0 5 0 0 + JTerm 105 2 0 4 1 0 + JTerm 105 2 0 4 0 1
      + JTerm 210 2 0 3 2 0 + JTerm 420 2 0 3 1 1 + JTerm 210 2 0 3 0 2 + JTerm 210 2 0 2 3 0
      + JTerm 630 2 0 2 2 1 + JTerm 630 2 0 2 1 2 + JTerm 210 2 0 2 0 3 + JTerm 105 2 0 1 4 0
      + JTerm 420 2 0 1 3 1 + JTerm 630 2 0 1 2 2 + JTerm 420 2 0 1 1 3 + JTerm 105 2 0 1 0 4
      + JTerm 21 2 0 0 5 0 + JTerm 105 2 0 0 4 1 + JTerm 210 2 0 0 3 2 + JTerm 210 2 0 0 2 3
      + JTerm 105 2 0 0 1 4 + JTerm 21 2 0 0 0 5 + JTerm 7 1 6 0 0 0 + JTerm 42 1 5 1 0 0
      + JTerm 42 1 5 0 1 0 + JTerm 42 1 5 0 0 1 + JTerm 105 1 4 2 0 0 + JTerm 210 1 4 1 1 0
      + JTerm 210 1 4 1 0 1 + JTerm 105 1 4 0 2 0 + JTerm 210 1 4 0 1 1 + JTerm 105 1 4 0 0 2
      + JTerm 140 1 3 3 0 0 + JTerm 420 1 3 2 1 0 + JTerm 420 1 3 2 0 1 + JTerm 420 1 3 1 2 0
      + JTerm 840 1 3 1 1 1 + JTerm 420 1 3 1 0 2 + JTerm 140 1 3 0 3 0 + JTerm 420 1 3 0 2 1
      + JTerm 420 1 3 0 1 2 + JTerm 140 1 3 0 0 3 + JTerm 105 1 2 4 0 0 + JTerm 420 1 2 3 1 0
      + JTerm 420 1 2 3 0 1 + JTerm 630 1 2 2 2 0 + JTerm 1260 1 2 2 1 1 + JTerm 630 1 2 2 0 2
      + JTerm 420 1 2 1 3 0 + JTerm 1260 1 2 1 2 1 + JTerm 1260 1 2 1 1 2 + JTerm 420 1 2 1 0 3
      + JTerm 105 1 2 0 4 0 + JTerm 420 1 2 0 3 1 + JTerm 630 1 2 0 2 2 + JTerm 420 1 2 0 1 3
      + JTerm 105 1 2 0 0 4 + JTerm 42 1 1 5 0 0 + JTerm 210 1 1 4 1 0 + JTerm 210 1 1 4 0 1
      + JTerm 420 1 1 3 2 0 + JTerm 840 1 1 3 1 1 + JTerm 420 1 1 3 0 2 + JTerm 420 1 1 2 3 0
      + JTerm 1260 1 1 2 2 1 + JTerm 1260 1 1 2 1 2 + JTerm 420 1 1 2 0 3 + JTerm 210 1 1 1 4 0
      + JTerm 840 1 1 1 3 1 + JTerm 1260 1 1 1 2 2 + JTerm 840 1 1 1 1 3 + JTerm 210 1 1 1 0 4
      + JTerm 42 1 1 0 5 0 + JTerm 210 1 1 0 4 1 + JTerm 420 1 1 0 3 2 + JTerm 420 1 1 0 2 3
      + JTerm 210 1 1 0 1 4 + JTerm 42 1 1 0 0 5 + JTerm 7 1 0 6 0 0 + JTerm 42 1 0 5 1 0
      + JTerm 42 1 0 5 0 1 + JTerm 105 1 0 4 2 0 + JTerm 210 1 0 4 1 1 + JTerm 105 1 0 4 0 2
      + JTerm 140 1 0 3 3 0 + JTerm 420 1 0 3 2 1 + JTerm 420 1 0 3 1 2 + JTerm 140 1 0 3 0 3
      + JTerm 105 1 0 2 4 0 + JTerm 420 1 0 2 3 1 + JTerm 630 1 0 2 2 2 + JTerm 420 1 0 2 1 3
      + JTerm 105 1 0 2 0 4 + JTerm 42 1 0 1 5 0 + JTerm 210 1 0 1 4 1 + JTerm 420 1 0 1 3 2
      + JTerm 420 1 0 1 2 3 + JTerm 210 1 0 1 1 4 + JTerm 42 1 0 1 0 5 + JTerm 7 1 0 0 6 0
      + JTerm 42 1 0 0 5 1 + JTerm 105 1 0 0 4 2 + JTerm 140 1 0 0 3 3 + JTerm 105 1 0 0 2 4
      + JTerm 42 1 0 0 1 5 + JTerm 7 1 0 0 0 6 + JTerm 1 0 7 0 0 0 + JTerm 7 0 6 1 0 0
      + JTerm 7 0 6 0 1 0 + JTerm 7 0 6 0 0 1 + JTerm 21 0 5 2 0 0 + JTerm 42 0 5 1 1 0
      + JTerm 42 0 5 1 0 1 + JTerm 21 0 5 0 2 0 + JTerm 42 0 5 0 1 1 + JTerm 21 0 5 0 0 2
      + JTerm 35 0 4 3 0 0 + JTerm 105 0 4 2 1 0 + JTerm 105 0 4 2 0 1 + JTerm 105 0 4 1 2 0
      + JTerm 210 0 4 1 1 1 + JTerm 105 0 4 1 0 2 + JTerm 35 0 4 0 3 0 + JTerm 105 0 4 0 2 1
      + JTerm 105 0 4 0 1 2 + JTerm 35 0 4 0 0 3 + JTerm 35 0 3 4 0 0 + JTerm 140 0 3 3 1 0
      + JTerm 140 0 3 3 0 1 + JTerm 210 0 3 2 2 0 + JTerm 420 0 3 2 1 1 + JTerm 210 0 3 2 0 2
      + JTerm 140 0 3 1 3 0 + JTerm 420 0 3 1 2 1 + JTerm 420 0 3 1 1 2 + JTerm 140 0 3 1 0 3
      + JTerm 35 0 3 0 4 0 + JTerm 140 0 3 0 3 1 + JTerm 210 0 3 0 2 2 + JTerm 140 0 3 0 1 3
      + JTerm 35 0 3 0 0 4 + JTerm 21 0 2 5 0 0 + JTerm 105 0 2 4 1 0 + JTerm 105 0 2 4 0 1
      + JTerm 210 0 2 3 2 0 + JTerm 420 0 2 3 1 1 + JTerm 210 0 2 3 0 2 + JTerm 210 0 2 2 3 0
      + JTerm 630 0 2 2 2 1 + JTerm 630 0 2 2 1 2 + JTerm 210 0 2 2 0 3 + JTerm 105 0 2 1 4 0
      + JTerm 420 0 2 1 3 1 + JTerm 630 0 2 1 2 2 + JTerm 420 0 2 1 1 3 + JTerm 105 0 2 1 0 4
      + JTerm 21 0 2 0 5 0 + JTerm 105 0 2 0 4 1 + JTerm 210 0 2 0 3 2 + JTerm 210 0 2 0 2 3
      + JTerm 105 0 2 0 1 4 + JTerm 21 0 2 0 0 5 + JTerm 7 0 1 6 0 0 + JTerm 42 0 1 5 1 0
      + JTerm 42 0 1 5 0 1 + JTerm 105 0 1 4 2 0 + JTerm 210 0 1 4 1 1 + JTerm 105 0 1 4 0 2
      + JTerm 140 0 1 3 3 0 + JTerm 420 0 1 3 2 1 + JTerm 420 0 1 3 1 2 + JTerm 140 0 1 3 0 3
      + JTerm 105 0 1 2 4 0 + JTerm 420 0 1 2 3 1 + JTerm 630 0 1 2 2 2 + JTerm 420 0 1 2 1 3
      + JTerm 105 0 1 2 0 4 + JTerm 42 0 1 1 5 0 + JTerm 210 0 1 1 4 1 + JTerm 420 0 1 1 3 2
      + JTerm 420 0 1 1 2 3 + JTerm 210 0 1 1 1 4 + JTerm 42 0 1 1 0 5 + JTerm 7 0 1 0 6 0
      + JTerm 42 0 1 0 5 1 + JTerm 105 0 1 0 4 2 + JTerm 140 0 1 0 3 3 + JTerm 105 0 1 0 2 4
      + JTerm 42 0 1 0 1 5 + JTerm 7 0 1 0 0 6 + JTerm 1 0 0 7 0 0 + JTerm 7 0 0 6 1 0
      + JTerm 7 0 0 6 0 1 + JTerm 21 0 0 5 2 0 + JTerm 42 0 0 5 1 1 + JTerm 21 0 0 5 0 2
      + JTerm 35 0 0 4 3 0 + JTerm 105 0 0 4 2 1 + JTerm 105 0 0 4 1 2 + JTerm 35 0 0 4 0 3
      + JTerm 35 0 0 3 4 0 + JTerm 140 0 0 3 3 1 + JTerm 210 0 0 3 2 2 + JTerm 140 0 0 3 1 3
      + JTerm 35 0 0 3 0 4 + JTerm 21 0 0 2 5 0 + JTerm 105 0 0 2 4 1 + JTerm 210 0 0 2 3 2
      + JTerm 210 0 0 2 2 3 + JTerm 105 0 0 2 1 4 + JTerm 21 0 0 2 0 5 + JTerm 7 0 0 1 6 0
      + JTerm 42 0 0 1 5 1 + JTerm 105 0 0 1 4 2 + JTerm 140 0 0 1 3 3 + JTerm 105 0 0 1 2 4
      + JTerm 42 0 0 1 1 5 + JTerm 7 0 0 1 0 6 + JTerm 1 0 0 0 7 0 + JTerm 7 0 0 0 6 1
      + JTerm 21 0 0 0 5 2 + JTerm 35 0 0 0 4 3 + JTerm 35 0 0 0 3 4 + JTerm 21 0 0 0 2 5
  + JTerm 7 0 0 0 1 6 + JTerm 1 0 0 0 0 7 := by
  simp only [JSum, JTerm, JMon]
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem section11_JSum_pow_seven_eq_P :
    section11 (ZMod 11) 6 (JSum ^ 7) = H11_P := by
  rw [JSum_pow_seven_expansion]
  simp [section11_add, JMonRes]
  simp [H11_P, JTerm, JMon]
  ring_nf

/-- **Decomposition of `(qPoch ZMod 11)^3`**: equals `J_0 + J_1 + J_3 + J_6 + J_{10}`.

Reason: by B2 `(qPoch)^3 = jacobiThetaPS` with `coeff = jts`.  In `ZMod 11`:
`(jts n : ZMod 11) ≠ 0` only when `n` is triangular `T_k` with `k ≢ 5 mod 11`,
and `T_k mod 11 ∈ {0, 1, 3, 6, 10}` (by direct mod-11 computation).  Coefficients
at other residues are 0 mod 11. -/
theorem qPochInfPS_cube_decompose_mod_11 :
    (qPochInfPS (ZMod 11))^3 = J 0 + J 1 + J 3 + J 6 + J 10 := by
  ext n
  -- LHS via B2: ((qPoch)^3).coeff n = (jts n : ZMod 11).
  have hB2 :
      ((qPochInfPS (ZMod 11))^3).coeff n =
        ((RNotesQseries.PartIV.Ch19.jacobiTripleSign n : ℤ) : ZMod 11) := by
    rw [RNotesQseries.Pending.JacobiCubeAnalyticToFormal.qPochInfPS_pow_three_eq_jacobiThetaPS]
    rw [RNotesQseries.PartIV.Ch19.coeff_jacobiThetaPS]
  -- Reduce RHS sum to 5 conditionals on (qPoch^3).coeff n.
  have hRHS :
      (J 0 + J 1 + J 3 + J 6 + J 10 : (ZMod 11)⟦X⟧).coeff n =
        (if n % 11 = 0 then ((qPochInfPS (ZMod 11))^3).coeff n else 0) +
        (if n % 11 = 1 then ((qPochInfPS (ZMod 11))^3).coeff n else 0) +
        (if n % 11 = 3 then ((qPochInfPS (ZMod 11))^3).coeff n else 0) +
        (if n % 11 = 6 then ((qPochInfPS (ZMod 11))^3).coeff n else 0) +
        (if n % 11 = 10 then ((qPochInfPS (ZMod 11))^3).coeff n else 0) := by
    simp only [J, section11, map_add, coeff_mk]
  rw [hRHS]
  -- Bridge n%11 to (n : ZMod 11).
  have h_nmod : (n : ZMod 11) = ((n % 11 : ℕ) : ZMod 11) := by
    conv_lhs => rw [← Nat.mod_add_div n 11]
    push_cast
    have : (11 : ZMod 11) = 0 := by decide
    rw [this]; ring
  -- Off-residue zero lemma.
  have h_zero_off :
      n % 11 ≠ 0 → n % 11 ≠ 1 → n % 11 ≠ 3 → n % 11 ≠ 6 → n % 11 ≠ 10 →
        ((qPochInfPS (ZMod 11))^3).coeff n = 0 := by
    intros h0 h1 h3 h6 h10
    rw [hB2]
    by_contra h_ne
    have h_res := RNotesQseries.PartIV.Ch17.jacobiTripleSign_nonzero_mod_11_residue n h_ne
    rw [h_nmod] at h_res
    have hlt : n % 11 < 11 := Nat.mod_lt n (by decide)
    -- Each case of h_res gives (((n%11 : ℕ) : ZMod 11) = i), forcing n%11 = i in ℕ.
    interval_cases (n % 11) <;>
      rcases h_res with hr | hr | hr | hr | hr <;>
        first
          | exact h0 rfl
          | exact h1 rfl
          | exact h3 rfl
          | exact h6 rfl
          | exact h10 rfl
          | exact absurd hr (by decide)
  -- Final case split: n%11 ∈ {0,...,10}, 11 cases.
  have hlt : n % 11 < 11 := Nat.mod_lt n (by decide)
  interval_cases (n % 11) <;> simp_all

/-- **Kind-one pentagonal residues mod 11**: for any `k`, `k(3k-1)/2 mod 11 ∈ {0,1,2,4,5,7}`. -/
theorem pentagonal_kind_one_mod_11 (k : ℕ) :
    (((k * (3 * k - 1) / 2 : ℕ) : ZMod 11) = 0) ∨
    (((k * (3 * k - 1) / 2 : ℕ) : ZMod 11) = 1) ∨
    (((k * (3 * k - 1) / 2 : ℕ) : ZMod 11) = 2) ∨
    (((k * (3 * k - 1) / 2 : ℕ) : ZMod 11) = 4) ∨
    (((k * (3 * k - 1) / 2 : ℕ) : ZMod 11) = 5) ∨
    (((k * (3 * k - 1) / 2 : ℕ) : ZMod 11) = 7) := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · subst hk0; left; simp
  -- k ≥ 1: standard cast.
  -- 2 * k(3k-1)/2 = k(3k-1) since k(3k-1) is even.
  have h_even : Even (k * (3 * k - 1)) := by
    rcases Nat.even_or_odd k with hek | hok
    · exact hek.mul_right _
    · refine Even.mul_left ?_ k
      obtain ⟨m, hm⟩ := hok
      have h1 : 3 * k - 1 = 6 * m + 2 := by rw [hm]; omega
      rw [h1]; exact ⟨3 * m + 1, by ring⟩
  obtain ⟨q, hq⟩ := h_even
  have hq' : k * (3 * k - 1) = 2 * q := by rw [hq]; ring
  have h_div : k * (3 * k - 1) / 2 = q := by
    rw [hq']; exact Nat.mul_div_cancel_left q (by decide)
  rw [h_div]
  -- For k ≥ 1: ((3*k - 1 : ℕ) : ZMod 11) = 3*(k : ZMod 11) - 1.
  have h_cast_3k : ((3 * k - 1 : ℕ) : ZMod 11) = 3 * (k : ZMod 11) - 1 := by
    have heq : (3 * k - 1 : ℕ) + 1 = 3 * k := by omega
    have h1 : (((3 * k - 1 : ℕ) + 1 : ℕ) : ZMod 11) = ((3 * k : ℕ) : ZMod 11) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 11) heq
    push_cast at h1
    linear_combination h1
  have h_2q_cast : (2 : ZMod 11) * (q : ZMod 11) = (k : ZMod 11) * (3 * (k : ZMod 11) - 1) := by
    have h2 : ((2 * q : ℕ) : ZMod 11) = ((k * (3 * k - 1) : ℕ) : ZMod 11) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 11) hq'.symm
    push_cast at h2
    rw [h_cast_3k] at h2
    linear_combination h2
  have h_q_eq : (q : ZMod 11) = 6 * ((k : ZMod 11) * (3 * (k : ZMod 11) - 1)) := by
    have h_inv : (6 : ZMod 11) * 2 = 1 := by decide
    calc (q : ZMod 11)
        = 1 * (q : ZMod 11) := (one_mul _).symm
      _ = (6 * 2) * (q : ZMod 11) := by rw [h_inv]
      _ = 6 * (2 * (q : ZMod 11)) := by ring
      _ = 6 * ((k : ZMod 11) * (3 * (k : ZMod 11) - 1)) := by rw [h_2q_cast]
  rw [h_q_eq]
  obtain ⟨k', hk'⟩ : ∃ k' : ZMod 11, (k : ZMod 11) = k' := ⟨(k : ZMod 11), rfl⟩
  rw [hk']
  fin_cases k' <;> decide

/-- **Kind-two pentagonal residues mod 11**: for any `k`, `k(3k+1)/2 mod 11 ∈ {0,1,2,4,5,7}`. -/
theorem pentagonal_kind_two_mod_11 (k : ℕ) :
    (((k * (3 * k + 1) / 2 : ℕ) : ZMod 11) = 0) ∨
    (((k * (3 * k + 1) / 2 : ℕ) : ZMod 11) = 1) ∨
    (((k * (3 * k + 1) / 2 : ℕ) : ZMod 11) = 2) ∨
    (((k * (3 * k + 1) / 2 : ℕ) : ZMod 11) = 4) ∨
    (((k * (3 * k + 1) / 2 : ℕ) : ZMod 11) = 5) ∨
    (((k * (3 * k + 1) / 2 : ℕ) : ZMod 11) = 7) := by
  -- k(3k+1) is always even.
  have h_even : Even (k * (3 * k + 1)) := by
    rcases Nat.even_or_odd k with hek | hok
    · exact hek.mul_right _
    · refine Even.mul_left ?_ k
      obtain ⟨m, hm⟩ := hok
      rw [hm]
      exact ⟨3 * m + 2, by ring⟩
  obtain ⟨q, hq⟩ := h_even
  have hq' : k * (3 * k + 1) = 2 * q := by rw [hq]; ring
  have h_div : k * (3 * k + 1) / 2 = q := by
    rw [hq']; exact Nat.mul_div_cancel_left q (by decide)
  rw [h_div]
  have h_2q_cast : (2 : ZMod 11) * (q : ZMod 11) = (k : ZMod 11) * (3 * (k : ZMod 11) + 1) := by
    have h2 : ((2 * q : ℕ) : ZMod 11) = ((k * (3 * k + 1) : ℕ) : ZMod 11) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 11) hq'.symm
    push_cast at h2
    linear_combination h2
  have h_q_eq : (q : ZMod 11) = 6 * ((k : ZMod 11) * (3 * (k : ZMod 11) + 1)) := by
    have h_inv : (6 : ZMod 11) * 2 = 1 := by decide
    calc (q : ZMod 11)
        = 1 * (q : ZMod 11) := (one_mul _).symm
      _ = (6 * 2) * (q : ZMod 11) := by rw [h_inv]
      _ = 6 * (2 * (q : ZMod 11)) := by ring
      _ = 6 * ((k : ZMod 11) * (3 * (k : ZMod 11) + 1)) := by rw [h_2q_cast]
  rw [h_q_eq]
  obtain ⟨k', hk'⟩ : ∃ k' : ZMod 11, (k : ZMod 11) = k' := ⟨(k : ZMod 11), rfl⟩
  rw [hk']
  fin_cases k' <;> decide

/-- **Pentagonal residues mod 11**: `pentagonalSign n mod 11 ≠ 0` implies
`n mod 11 ∈ {0, 1, 2, 4, 5, 7}`.

Used to show `(expand 11 qPoch · qPoch) ZMod 11` has zero coefficient at
residues `{3, 6, 8, 9, 10}`. -/
theorem pentagonalSign_mod_11_residue (n : ℕ)
    (h : ((RNotesQseries.PartI.Ch04Franklin.pentagonalSign n : ℤ) : ZMod 11) ≠ 0) :
    (n : ZMod 11) = 0 ∨ (n : ZMod 11) = 1 ∨ (n : ZMod 11) = 2 ∨
    (n : ZMod 11) = 4 ∨ (n : ZMod 11) = 5 ∨ (n : ZMod 11) = 7 := by
  -- Unfold the def: pentagonalSign n ≠ 0 forces one of two finds to succeed.
  unfold RNotesQseries.PartI.Ch04Franklin.pentagonalSign at h
  -- Case on the outer match.
  cases h_find1 : (List.range (n + 1)).find? (fun k => decide (n = k * (3 * k - 1) / 2)) with
  | some k =>
      have hpred := (List.find?_eq_some_iff_append.mp h_find1).1
      simp only [decide_eq_true_eq] at hpred
      rw [hpred]
      exact pentagonal_kind_one_mod_11 k
  | none =>
      rw [h_find1] at h
      cases h_find2 : (List.range (n + 1)).find?
            (fun k => decide (0 < k ∧ n = k * (3 * k + 1) / 2)) with
      | some k =>
          have hpred := (List.find?_eq_some_iff_append.mp h_find2).1
          simp only [decide_eq_true_eq] at hpred
          rw [hpred.2]
          exact pentagonal_kind_two_mod_11 k
      | none =>
          rw [h_find2] at h
          simp at h

/-- **Frobenius cube-power identity**: `(qPoch ZMod 11)^{12} = (expand 11 qPoch) · qPoch`. -/
theorem qPochInfPS_pow_twelve_mod_11 :
    (qPochInfPS (ZMod 11))^12 =
      (PowerSeries.expand 11 (by decide) (qPochInfPS (ZMod 11))) * qPochInfPS (ZMod 11) := by
  -- (qPoch)^12 = (qPoch)^11 · qPoch.  Frobenius: (qPoch)^11 = expand 11 qPoch in ZMod 11.
  rw [show (qPochInfPS (ZMod 11))^12 =
      (qPochInfPS (ZMod 11))^11 * qPochInfPS (ZMod 11) from by ring]
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [qPochInfPS_pow_eq_expand 11 (by decide)]

/-- **Coefficient zero off pentagonal residues**: for `r ∈ {3, 6, 8, 9, 10}`,
`((expand 11 qPoch * qPoch) ZMod 11).coeff (11n+r) = 0`.

Reason: convolution sum requires `(qPoch).coeff j ≠ 0` for some `j ≡ r (mod 11)`,
but `qPoch.coeff j = pentagonalSign j` is non-zero mod 11 only when `j mod 11 ∈ {0,1,2,4,5,7}`. -/
theorem coeff_expand_mul_qPoch_zero_off_pentagonal (r : ℕ)
    (hr : r = 3 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 10) (n : ℕ) :
    ((PowerSeries.expand 11 (by decide) (qPochInfPS (ZMod 11))) *
      qPochInfPS (ZMod 11)).coeff (11 * n + r) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  -- Coefficient of expand 11 at i is 0 unless 11 | i.
  by_cases h_div : 11 ∣ i
  · -- Then j ≡ r (mod 11), but pentagonalSign j ≡ 0 (mod 11).
    have h_j_mod : (j : ZMod 11) = (r : ZMod 11) := by
      obtain ⟨m, hm⟩ := h_div
      have h_sum : j = 11 * n + r - i := by omega
      have : ((j : ℕ) : ZMod 11) = ((11 * n + r - i : ℕ) : ZMod 11) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 11) h_sum
      -- j + i = 11n + r in ℕ, so (j : ZMod 11) + (i : ZMod 11) = (11n+r : ZMod 11) = r.
      have h_sum_z : (j : ZMod 11) + (i : ZMod 11) = (r : ZMod 11) := by
        have : ((j + i : ℕ) : ZMod 11) = ((11 * n + r : ℕ) : ZMod 11) := by
          have hadd : j + i = 11 * n + r := by omega
          exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 11) hadd
        push_cast at this
        have h11 : (11 : ZMod 11) = 0 := by decide
        rw [h11] at this
        linear_combination this
      have h_i_z : (i : ZMod 11) = 0 := by
        rw [hm]; push_cast
        have h11 : (11 : ZMod 11) = 0 := by decide
        rw [h11]; ring
      rw [h_i_z, add_zero] at h_sum_z
      exact h_sum_z
    have h_qPoch_zero : (qPochInfPS (ZMod 11)).coeff j = 0 := by
      rw [coeff_qPochInfPS_eq_pentagonalSign]
      by_contra h_ne
      have h_res := pentagonalSign_mod_11_residue j h_ne
      rw [h_j_mod] at h_res
      rcases hr with hr_eq | hr_eq | hr_eq | hr_eq | hr_eq <;>
        rw [hr_eq] at h_res <;>
        rcases h_res with h | h | h | h | h | h <;>
        exact absurd h (by decide)
    change (PowerSeries.expand 11 _ (qPochInfPS (ZMod 11))).coeff i *
        (qPochInfPS (ZMod 11)).coeff j = 0
    rw [h_qPoch_zero, mul_zero]
  · -- expand 11 has coeff 0 when 11 ∤ i.
    have h_exp_zero : (PowerSeries.expand 11 (by decide) (qPochInfPS (ZMod 11))).coeff i = 0 := by
      rw [PowerSeries.coeff_expand]
      simp [h_div]
    change (PowerSeries.expand 11 _ (qPochInfPS (ZMod 11))).coeff i *
        (qPochInfPS (ZMod 11)).coeff j = 0
    rw [h_exp_zero, zero_mul]

/-- **Cube power vanishing off pentagonal residues**:
`((qPoch ZMod 11)^12).coeff (11n+r) = 0` for `r ∈ {3, 6, 8, 9, 10}`.

This is the **key Hirschhorn relation** (3.5.6)–(3.5.10) on the J_i power series:
when written as `(J_0+J_1+J_3+J_6+J_10)^4`, the coefficient at residue `r ∈ {3,6,8,9,10}`
mod 11 must vanish, yielding 5 polynomial identities. -/
theorem coeff_qPochInfPS_pow_twelve_zero_off_pentagonal (r : ℕ)
    (hr : r = 3 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 10) (n : ℕ) :
    ((qPochInfPS (ZMod 11))^12).coeff (11 * n + r) = 0 := by
  rw [qPochInfPS_pow_twelve_mod_11]
  exact coeff_expand_mul_qPoch_zero_off_pentagonal r hr n

theorem section11_qPochInfPS_pow_twelve_zero_off_pentagonal (r : ℕ)
    (hr : r = 3 ∨ r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 10) :
    section11 (ZMod 11) r ((qPochInfPS (ZMod 11))^12) = 0 := by
  ext n
  rw [coeff_section11]
  by_cases hn : n % 11 = r
  · rw [if_pos hn]
    have hn_eq : n = 11 * (n / 11) + r := by
      calc
        n = n % 11 + 11 * (n / 11) := (Nat.mod_add_div n 11).symm
        _ = r + 11 * (n / 11) := by rw [hn]
        _ = 11 * (n / 11) + r := by omega
    rw [hn_eq]
    exact coeff_qPochInfPS_pow_twelve_zero_off_pentagonal r hr (n / 11)
  · rw [if_neg hn]
    simp

set_option maxHeartbeats 4000000 in
theorem JSum_eq_qPochInfPS_cube :
    JSum = (qPochInfPS (ZMod 11))^3 := by
  simpa [JSum] using qPochInfPS_cube_decompose_mod_11.symm

theorem JSum_pow_four_eq_qPochInfPS_pow_twelve :
    JSum ^ 4 = (qPochInfPS (ZMod 11))^12 := by
  rw [JSum_eq_qPochInfPS_cube]
  ring

theorem H11_R3_eq_zero : H11_R3 = 0 := by
  have h : section11 (ZMod 11) 3 (JSum ^ 4) = 0 := by
    rw [JSum_pow_four_eq_qPochInfPS_pow_twelve]
    exact section11_qPochInfPS_pow_twelve_zero_off_pentagonal 3 (by simp)
  rwa [section11_JSum_pow_four_eq_R3] at h

theorem H11_R6_eq_zero : H11_R6 = 0 := by
  have h : section11 (ZMod 11) 6 (JSum ^ 4) = 0 := by
    rw [JSum_pow_four_eq_qPochInfPS_pow_twelve]
    exact section11_qPochInfPS_pow_twelve_zero_off_pentagonal 6 (by simp)
  rwa [section11_JSum_pow_four_eq_R6] at h

theorem H11_R8_eq_zero : H11_R8 = 0 := by
  have h : section11 (ZMod 11) 8 (JSum ^ 4) = 0 := by
    rw [JSum_pow_four_eq_qPochInfPS_pow_twelve]
    exact section11_qPochInfPS_pow_twelve_zero_off_pentagonal 8 (by simp)
  rwa [section11_JSum_pow_four_eq_R8] at h

theorem H11_R9_eq_zero : H11_R9 = 0 := by
  have h : section11 (ZMod 11) 9 (JSum ^ 4) = 0 := by
    rw [JSum_pow_four_eq_qPochInfPS_pow_twelve]
    exact section11_qPochInfPS_pow_twelve_zero_off_pentagonal 9 (by simp)
  rwa [section11_JSum_pow_four_eq_R9] at h

theorem H11_R10_eq_zero : H11_R10 = 0 := by
  have h : section11 (ZMod 11) 10 (JSum ^ 4) = 0 := by
    rw [JSum_pow_four_eq_qPochInfPS_pow_twelve]
    exact section11_qPochInfPS_pow_twelve_zero_off_pentagonal 10 (by simp)
  rwa [section11_JSum_pow_four_eq_R10] at h

set_option maxHeartbeats 4000000 in
theorem H11_P_eq_zero : H11_P = 0 := by
  have hcomb :
      H11_P =
        (10*(J 1)*(J 3)*(J 10) + 10*(J 1)^3 + 4*(J 0)^2*(J 3)) * H11_R3
      + (4*(J 6)^2*(J 10) + 10*(J 0)*(J 1)*(J 10) + 10*(J 0)^3) * H11_R6
      + (10*(J 3)^3 + 4*(J 0)*(J 10)^2 + 10*(J 0)*(J 3)*(J 6)) * H11_R8
      + (10*(J 10)^3 + 10*(J 3)*(J 6)*(J 10) + 4*(J 1)^2*(J 6)) * H11_R9
      + (10*(J 6)^3 + 4*(J 1)*(J 3)^2 + 10*(J 0)*(J 1)*(J 6)) * H11_R10 := by
    simpa [H11_P, H11_R3, H11_R6, H11_R8, H11_R9, H11_R10]
      using (RNotesQseries.Pending.HirschhornComb.hirschhorn_P_eq_combination
        (R := (ZMod 11)⟦X⟧) (J 0) (J 1) (J 3) (J 6) (J 10))
  rw [H11_R3_eq_zero, H11_R6_eq_zero, H11_R8_eq_zero, H11_R9_eq_zero,
    H11_R10_eq_zero] at hcomb
  simpa using hcomb

theorem section11_JSum_pow_seven_eq_zero :
    section11 (ZMod 11) 6 (JSum ^ 7) = 0 := by
  rw [section11_JSum_pow_seven_eq_P, H11_P_eq_zero]

/-! ### Reduction: 30-monomial claim ⇒ headline

In `ZMod 11`, by Frobenius `(qPoch)^11 = expand 11 qPoch`, so
`(qPoch)^21 = (qPoch)^11 · (qPoch)^10 = expand 11 qPoch · (qPoch)^10`.

Taking the coefficient at `11k+6`:
  `(qPoch)^21.coeff (11k+6) = Σ_{m=0}^{k} qPoch.coeff(m) · (qPoch)^10.coeff (11(k-m)+6)`
                            = `(qPoch)^10.coeff (11k+6)` (m=0 term)
                              + `Σ_{m=1}^{k} qPoch.coeff(m) · (qPoch)^10.coeff (11(k-m)+6)`.

So **if** `(qPoch)^21.coeff (11k+6) = 0` for all `k`, **then** by strong induction
on `k`, `(qPoch)^10.coeff (11k+6) = 0` for all `k`.

The Hirschhorn §3.5 30-monomial argument proves the antecedent.  We isolate
this as an explicit hypothesis: closing it remains future work, but the
reduction itself is now formalized. -/

/-- **Reduction**: from `((qPoch)^21).coeff (11k+6) = 0` (Hirschhorn 30-monomial)
to `((qPoch)^10).coeff (11k+6) = 0` (algebraic core of headline). -/
theorem coeff_qPochInfPS_pow_ten_at_11n_plus_6_eq_zero
    (h21 : ∀ k, ((qPochInfPS (ZMod 11))^21).coeff (11 * k + 6) = 0) :
    ∀ k, ((qPochInfPS (ZMod 11))^10).coeff (11 * k + 6) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
    -- (qPoch)^21 = expand 11 qPoch · (qPoch)^10
    have h_pow21 : (qPochInfPS (ZMod 11))^21 =
        (PowerSeries.expand 11 (by decide) (qPochInfPS (ZMod 11))) *
          (qPochInfPS (ZMod 11))^10 := by
      have : (qPochInfPS (ZMod 11))^21 =
          (qPochInfPS (ZMod 11))^11 * (qPochInfPS (ZMod 11))^10 := by ring
      rw [this, qPochInfPS_pow_eq_expand 11 (by decide)]
    have h_assumed := h21 k
    rw [h_pow21, PowerSeries.coeff_mul] at h_assumed
    -- For each (i, j) ∈ antidiagonal, the only contribution with non-zero factor:
    --   (i, j) = (0, 11k+6): factor = 1 · (qPoch)^10.coeff(11k+6) = LHS.
    --   (i, j) = (11m, 11(k-m)+6) for m ≥ 1: factor = qPoch.coeff(m) · 0 = 0  (by IH)
    --   (i, j) with 11∤i: factor = 0
    -- Define f : Sym → ZMod 11 and split the sum.
    classical
    set f : ℕ × ℕ → ZMod 11 := fun p =>
      (PowerSeries.expand 11 (by decide) (qPochInfPS (ZMod 11))).coeff p.1 *
        ((qPochInfPS (ZMod 11))^10).coeff p.2 with hf_def
    have hfk : f (0, 11 * k + 6) = ((qPochInfPS (ZMod 11))^10).coeff (11 * k + 6) := by
      simp only [hf_def]
      rw [PowerSeries.coeff_expand]
      simp [coeff_zero_qPochInfPS]
    have h_other_zero : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (11 * k + 6),
        p ≠ (0, 11 * k + 6) → f p = 0 := by
      rintro ⟨i, j⟩ hij h_ne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      simp only [hf_def]
      by_cases h_div : 11 ∣ i
      · obtain ⟨m, hm⟩ := h_div
        rcases Nat.eq_zero_or_pos m with hm0 | hmp
        · subst hm0
          simp at hm
          subst hm
          have hj : j = 11 * k + 6 := by omega
          subst hj
          exact absurd rfl h_ne
        · have hj_eq : j = 11 * (k - m) + 6 := by omega
          have hk_m_lt : k - m < k := by omega
          have hIH := IH (k - m) hk_m_lt
          rw [hj_eq, hIH, mul_zero]
      · have h_exp_zero :
            (PowerSeries.expand 11 (by decide) (qPochInfPS (ZMod 11))).coeff i = 0 := by
          rw [PowerSeries.coeff_expand]; simp [h_div]
        rw [h_exp_zero, zero_mul]
    have h_mem : (0, 11 * k + 6) ∈ Finset.HasAntidiagonal.antidiagonal (11 * k + 6) := by
      simp [Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← Finset.add_sum_erase _ _ h_mem] at h_assumed
    have h_erase_zero :
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (11 * k + 6)).erase (0, 11 * k + 6), f p = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_erase] at hp
      exact h_other_zero p hp.2 hp.1
    rw [h_erase_zero, add_zero] at h_assumed
    -- h_assumed : f (0, 11 * k + 6) = 0 (after unfolding), i.e.,
    --             expand.coeff(0) * (qPoch)^10.coeff(11k+6) = 0.
    change f (0, 11 * k + 6) = 0 at h_assumed
    rw [hfk] at h_assumed
    exact h_assumed





/-- **Hirschhorn 30-monomial claim** (Hirschhorn §3.5, *The Power of q* 2017):
the 21st power of `qPoch` over `ZMod 11` has zero coefficient at every index
of form `11k+6`; equivalently `section11 6 (S^7) = 0` where `S = (qPoch)^3`.

**What is now PROVEN** (so this is no longer a black box):
* `S = J_0 + J_1 + J_3 + J_6 + J_{10}` (`qPochInfPS_cube_decompose_mod_11`).
* The 5 J-relations `section11 r (S^4) = section11 r ((qPoch)^12) = 0` for
  `r ∈ {3,6,8,9,10}` (`coeff_qPochInfPS_pow_twelve_zero_off_pentagonal`).
* **Hirschhorn's "left as an exercise" combination identity** — the core algebra
  `P = M_3 R_3 + M_6 R_6 + M_8 R_8 + M_9 R_9 + M_{10} R_{10}` over any char-11
  ring (`Chapter17_Hirschhorn_Combination.hirschhorn_P_eq_combination`), where
  `P` is the residue-6 part of `(J_0+J_1+J_3+J_6+J_{10})^7` (eq 3.5.3, 30
  monomials) and `R_r` are the residue-`r` parts of the 4th power.  The explicit
  `P`, `R_r`, `M_r` and the integer certificate `(ΣM_rR_r)−P = 11·Q` are computed
  in `scripts/hirschhorn_mod11_{compute,solve}.py`.

The residue-extraction dictionary is formalized above:
  `section11 6 (S^7) = P(J_0,…,J_{10})`  and  `section11 r (S^4) = R_r(J_0,…)`,
i.e. `section11 t` of a power of `S` equals the explicit residue-`t`
J-polynomial.  The proof then is:
`section11 6 (S^7) = P(J) = Σ M_r(J)·R_r(J) = Σ M_r(J)·0 = 0`. -/
theorem coeff_qPochInfPS_pow_twentyone_at_11n_plus_6_eq_zero :
    ∀ k, ((qPochInfPS (ZMod 11))^21).coeff (11 * k + 6) = 0 := by
  intro k
  have hmod : (11 * k + 6) % 11 = 6 := by omega
  have hsec_coeff : (JSum ^ 7).coeff (11 * k + 6) = 0 := by
    have h := congrArg (fun φ : (ZMod 11)⟦X⟧ => φ.coeff (11 * k + 6))
      section11_JSum_pow_seven_eq_zero
    change (section11 (ZMod 11) 6 (JSum ^ 7)).coeff (11 * k + 6) = 0 at h
    rw [coeff_section11] at h
    simpa [hmod] using h
  rw [show (qPochInfPS (ZMod 11))^21 = ((qPochInfPS (ZMod 11))^3)^7 by ring]
  rw [← JSum_eq_qPochInfPS_cube]
  exact hsec_coeff

/-- **Formal-PS strong form**: `((qPochInfPS (ZMod 11))^10).coeff (11n+6) = 0`.

This packages the Hirschhorn 21st-power vanishing with the Frobenius descent
`(qPoch)^21 = expand 11 qPoch · (qPoch)^10`. -/
theorem coeff_qPochInfPS_pow_ten_at_11n_plus_6_eq_zero_unconditional (n : ℕ) :
    ((qPochInfPS (ZMod 11))^10).coeff (11 * n + 6) = 0 :=
  coeff_qPochInfPS_pow_ten_at_11n_plus_6_eq_zero
    coeff_qPochInfPS_pow_twentyone_at_11n_plus_6_eq_zero n



/-- **HEADLINE (target)**: `∀ n, 11 ∣ p(11n+6)`. -/
theorem ramanujan_11_dvd_p_11n_plus_6 :
    ∀ n, 11 ∣ RNotesQseries.Ch01.partitionCount (11 * n + 6) := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro n
  apply (ZMod.natCast_eq_zero_iff _ 11).mp
  refine ramanujan_from_pochInf_vanishes 11 (by decide) 6 (by decide) ?_ n
  intro m
  rw [show (11 - 1 : ℕ) = 10 from rfl]
  exact coeff_qPochInfPS_pow_ten_at_11n_plus_6_eq_zero_unconditional m



















































































































































































































































































end Hirschhorn11
end Pending
end RNotesQseries


