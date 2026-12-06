-- Prove2me | Definitions.hex_52.hex_1f.Def_RNotes_PartIII_Chapter06_EtaEuclideanArithmetic
-- name    : RNotes_PartIII_Chapter06_EtaEuclideanArithmetic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:04:04.475909+00:00
-- url     : https://prove2.me/theorems/521f9858-05ad-5cdd-ae0a-eabed9bacb5a
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaEuclideanArithmetic
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaEuclideanArithmetic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaEuclideanArithmetic of the rnote repository at 70aab5fc.

import Definitions.hex_f5.hex_41.Def_RNotes_PartIII_Chapter06_DedekindNegativeInverse
import Definitions.hex_d4.hex_5b.Def_RNotes_PartIII_Chapter06_DedekindReciprocity
import Definitions.hex_ba.hex_d5.Def_RNotes_PartIII_Chapter06_EtaTranslations

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaEuclideanArithmetic
open Complex
open DedekindResidues ZuckermanFiniteMultipliers

noncomputable def phase (a c : ℕ) (d : ℤ) : ℝ :=
  ((a : ℝ) + d) / (12 * c) - dedekindPhase a c

theorem coprime_of_det {a c : ℕ} {b d : ℤ} (hdet : (a : ℤ) * d - b * c = 1) : a.Coprime c := by
  have ha : ((Nat.gcd a c : ℕ) : ℤ) ∣ a := by exact_mod_cast Nat.gcd_dvd_left a c
  have hc : ((Nat.gcd a c : ℕ) : ℤ) ∣ c := by exact_mod_cast Nat.gcd_dvd_right a c
  have hd : ((Nat.gcd a c : ℕ) : ℤ) ∣ 1 := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_left ha d) (dvd_mul_of_dvd_right hc b)
  have hdNat : Nat.gcd a c ∣ 1 := by exact_mod_cast hd
  exact Nat.dvd_one.mp hdNat

/-- Quotient used to normalize the top-left entry after an S-step. -/
def reduceN (a c : ℕ) : ℤ := -((-(c : ℤ)) / a)
/-- Least nonnegative top-left entry after the same normalized S-step. -/
def reduceA (a c : ℕ) : ℕ := ((-(c : ℤ)) % a).toNat

theorem reduceA_cast {a c : ℕ} (ha : 0 < a) :
    (reduceA a c : ℤ) = (-(c : ℤ)) % a := by
  unfold reduceA
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast ha.ne'))

theorem reduceA_lt {a c : ℕ} (ha : 0 < a) : reduceA a c < a := by
  have he := Int.emod_lt_of_pos (-(c : ℤ)) (show (0 : ℤ) < a by exact_mod_cast ha)
  rw [← reduceA_cast ha] at he
  exact_mod_cast he

theorem reduce_relation {a c : ℕ} (ha : 0 < a) :
    (reduceA a c : ℤ) = reduceN a c * a - c := by
  rw [reduceA_cast ha]
  unfold reduceN
  have he := Int.emod_add_mul_ediv (-(c : ℤ)) (a : ℤ)
  nlinarith only [he]

theorem reduce_det {a c : ℕ} {b d : ℤ} (ha : 0 < a)
    (hdet : (a : ℤ) * d - b * c = 1) :
    (reduceA a c : ℤ) * b - (reduceN a c * b - d) * a = 1 := by
  rw [reduce_relation ha]
  nlinarith only [hdet]

/-- Exact arithmetic phase increment for the normalized Euclidean S/T step.
This is the point where the proved Dedekind reciprocity enters. -/
theorem phase_reduce {a c : ℕ} {b d : ℤ} (ha : 0 < a) (hc : 0 < c)
    (hdet : (a : ℤ) * d - b * c = 1) :
    phase (reduceA a c) a b = phase a c d + (reduceN a c : ℝ) / 12 - 1 / 4 := by
  have hh := coprime_of_det hdet
  have hr := reduce_relation (c := c) ha
  have hadd : c + reduceA a c ≡ 0 [MOD a] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    have hi : (a : ℤ) ∣ (c : ℤ) + reduceA a c := ⟨reduceN a c, by rw [hr]; ring⟩
    exact_mod_cast hi
  have hs := dedekindPhase_neg_congr ha hh.symm hadd
  have hrec := dedekindPhase_reciprocity ha hc hh
  have hs' : dedekindPhase c a =
      -1 / 4 + ((a : ℝ) / c + (c : ℝ) / a + 1 / ((a : ℝ) * c)) / 12 - dedekindPhase a c := by
    linarith only [hrec]
  have hrR : (reduceA a c : ℝ) = (reduceN a c : ℝ) * a - c := by exact_mod_cast hr
  have hdetR : (a : ℝ) * d - (b : ℝ) * c = 1 := by exact_mod_cast hdet
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hb : (b : ℝ) = ((a : ℝ) * d - 1) / c := by
    apply (eq_div_iff hc0).mpr
    linarith only [hdetR]
  unfold phase
  rw [hs, hs', hrR, hb]
  field_simp
  ring

end RNotes.PartIII.Chapter06.EtaEuclideanArithmetic


