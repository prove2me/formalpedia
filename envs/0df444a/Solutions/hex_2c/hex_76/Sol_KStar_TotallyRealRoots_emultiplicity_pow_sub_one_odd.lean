-- Prove2me | solution 1 for KStar.TotallyRealRoots.emultiplicity_pow_sub_one_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:42.300553+00:00
-- url     : https://prove2.me/submissions/6f0d642d-ee9d-4ef0-aa52-e7f538bfaafa

import Definitions.hex_56.hex_65.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_LeNuIffPowMemPrinc
import Definitions.hex_1a.hex_65.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EmultiplicityPowSubOneOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
private theorem lte_not_dvd_natCast {m : ℕ} (hm : ¬ l ∣ m) : ¬ (l : ℤ_[l]) ∣ (m : ℤ_[l]) := by
  rintro ⟨c, hc⟩
  apply hm
  have h := congrArg PadicInt.toZMod hc
  rw [map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_mul] at h
  exact (ZMod.natCast_eq_zero_iff m l).mp h
private theorem lte_not_dvd_of_dvd_sub_one {u : ℤ_[l]} (hu : (l : ℤ_[l]) ∣ u - 1) :
    ¬ (l : ℤ_[l]) ∣ u := by
  intro h
  have h1 : (l : ℤ_[l]) ∣ 1 := by
    have := dvd_sub h hu
    rwa [sub_sub_cancel] at this
  exact PadicInt.prime_p.not_unit (isUnit_of_dvd_one h1)
private theorem lte_reduce {u : ℤ_[l]} (hu : (l : ℤ_[l]) ∣ u - 1)
    (h : ∀ k : ℕ, emultiplicity (l : ℤ_[l]) (u ^ l ^ k - 1) =
      emultiplicity (l : ℤ_[l]) (u - 1) + k) (n : ℕ) :
    emultiplicity (l : ℤ_[l]) (u ^ n - 1) =
      emultiplicity (l : ℤ_[l]) (u - 1) + emultiplicity l n := by
  rcases n with - | n
  · simp
  have hfin : FiniteMultiplicity l (n + 1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨(Fact.out : l.Prime).ne_one, n.succ_pos⟩
  rcases emultiplicity_eq_coe.mp hfin.emultiplicity_eq_multiplicity with ⟨⟨c, hc⟩, hnot⟩
  set k := multiplicity l (n + 1) with hk
  have hcl : ¬ l ∣ c := by
    rintro ⟨d, rfl⟩
    exact hnot ⟨d, by rw [hc, pow_succ, mul_assoc]⟩
  have hx : (l : ℤ_[l]) ∣ u ^ l ^ k - 1 := by
    have := sub_dvd_pow_sub_pow u 1 (l ^ k)
    rw [one_pow] at this
    exact hu.trans this
  have e : u ^ (l ^ k * c) - 1 = (u ^ l ^ k) ^ c - 1 ^ c := by rw [one_pow, pow_mul]
  rw [hfin.emultiplicity_eq_multiplicity, ← hk]
  conv_lhs => rw [hc, e]
  rw [emultiplicity_pow_sub_pow_of_prime PadicInt.prime_p hx (lte_not_dvd_of_dvd_sub_one hx)
    (lte_not_dvd_natCast hcl), h k]
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
namespace KStar.TotallyRealRoots
theorem _root_.solution (hl : l ≠ 2) {u : ℤ_[l]} (hu : (l : ℤ_[l]) ∣ u - 1) (n : ℕ) :
    emultiplicity (l : ℤ_[l]) (u ^ n - 1) =
      emultiplicity (l : ℤ_[l]) (u - 1) + emultiplicity l n := by
  refine lte_reduce hu (fun k => ?_) n
  have h := emultiplicity_pow_prime_pow_sub_pow_prime_pow (p := l) (x := u) (y := 1)
    PadicInt.prime_p ((Fact.out : l.Prime).odd_of_ne_two hl) hu (lte_not_dvd_of_dvd_sub_one hu) k
  rwa [one_pow] at h
end KStar.TotallyRealRoots
