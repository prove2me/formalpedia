-- Prove2me | solution 1 for LevelStatements.Ln03.factV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:15:38.410371+00:00
-- url     : https://prove2.me/submissions/fc6a4ff3-3283-4e92-a2ed-4acb78f2c6c4

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation
import Theorems.hex_91.hex_b8.Thm_LevelStatements_Ln03_pow_dvd_iff_le_valuation
import Theorems.hex_0f.hex_cf.Thm_LevelStatements_Ln03_emultiplicity_prime_eq_valuation
import Theorems.hex_17.hex_fd.Thm_LevelStatements_Ln03_not_dvd_natCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
private theorem prime_natCast_padicInt : Prime (l : ℤ_[l]) := by
  first
  | exact PadicInt.prime_p
  | exact UniqueFactorizationMonoid.irreducible_iff_prime.mp PadicInt.irreducible_p
  | exact PadicInt.irreducible_p.prime
variable {LL : Type*} [Field LL] [CharZero LL]
end LevelStatements.Ln03
end

set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace LevelStatements.Ln03
theorem _root_.solution (hl2 : l ≠ 2) (u : ℤ_[l]) (hu : (u - 1).valuation = 1) (m : ℕ) (hm : m ≠ 0) :
    (u ^ m - 1).valuation = 1 + padicValNat l m := by
  have hl := (Fact.out : l.Prime)
  have hprime : Prime (l : ℤ_[l]) := prime_natCast_padicInt
  have hu0 : u - 1 ≠ 0 := by
    intro h
    rw [h, PadicInt.valuation_zero] at hu
    omega
  have hdvd : (l : ℤ_[l]) ∣ u - 1 := by
    have := (pow_dvd_iff_le_valuation (u - 1) hu0 1).2 (by rw [hu])
    rwa [pow_one] at this
  have hndvd : ¬ (l : ℤ_[l]) ∣ u := by
    intro h
    have h1 : (l : ℤ_[l]) ∣ 1 := by
      have := dvd_sub h hdvd
      rwa [sub_sub_cancel] at this
    exact hprime.not_unit (isUnit_of_dvd_one h1)
  have hodd : Odd l := hl.odd_of_ne_two hl2
  obtain ⟨e, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm l hl.ne_one
  have hm'0 : m' ≠ 0 := by
    rintro rfl
    exact hm' (dvd_zero l)
  have hval : padicValNat l (l ^ e * m') = e := by
    rw [padicValNat.mul (pow_ne_zero _ hl.ne_zero) hm'0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm', add_zero]
  rw [hval]
  have hE1 : emultiplicity (l : ℤ_[l]) (u ^ (l ^ e) - 1) =
      emultiplicity (l : ℤ_[l]) (u - 1) + e := by
    have h : emultiplicity (l : ℤ_[l]) (u ^ (l ^ e) - 1 ^ (l ^ e)) =
        emultiplicity (l : ℤ_[l]) (u - 1) + e := by
      first
      | exact emultiplicity_pow_prime_pow_sub_pow_prime_pow hprime hodd hdvd hndvd e
      | exact multiplicity.emultiplicity_pow_prime_pow_sub_pow_prime_pow hprime hodd hdvd hndvd e
      | exact multiplicity.pow_prime_pow_sub_pow_prime_pow hprime hodd hdvd hndvd e
    rwa [one_pow] at h
  have hE2 : emultiplicity (l : ℤ_[l]) ((u ^ (l ^ e)) ^ m' - 1) =
      emultiplicity (l : ℤ_[l]) (u ^ (l ^ e) - 1) := by
    have hx1 : (l : ℤ_[l]) ∣ u ^ (l ^ e) - 1 := by
      have := sub_dvd_pow_sub_pow u 1 (l ^ e)
      rw [one_pow] at this
      exact hdvd.trans this
    have hx2 : ¬ (l : ℤ_[l]) ∣ u ^ (l ^ e) := fun h => hndvd (hprime.dvd_of_dvd_pow h)
    have hx3 : ¬ (l : ℤ_[l]) ∣ (m' : ℤ_[l]) := not_dvd_natCast m' hm'
    have h : emultiplicity (l : ℤ_[l]) ((u ^ (l ^ e)) ^ m' - 1 ^ m') =
        emultiplicity (l : ℤ_[l]) (u ^ (l ^ e) - 1) := by
      first
      | exact emultiplicity_pow_sub_pow_of_prime hprime hx1 hx2 hx3
      | exact multiplicity.emultiplicity_pow_sub_pow_of_prime hprime hx1 hx2 hx3
      | exact multiplicity.pow_sub_pow_of_prime hprime hx1 hx2 hx3
    rwa [one_pow] at h
  have htot : emultiplicity (l : ℤ_[l]) (u ^ (l ^ e * m') - 1) = ((1 + e : ℕ) : ℕ∞) := by
    rw [pow_mul, hE2, hE1, emultiplicity_prime_eq_valuation _ hu0, hu]
    first
    | norm_cast
    | simp
  have hne : u ^ (l ^ e * m') - 1 ≠ 0 := by
    intro h
    rw [h, emultiplicity_zero] at htot
    first
    | exact ENat.top_ne_coe _ htot
    | simp at htot
  rw [emultiplicity_prime_eq_valuation _ hne] at htot
  exact_mod_cast htot
end LevelStatements.Ln03
