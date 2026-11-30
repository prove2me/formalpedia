-- Prove2me | solution 1 for KStar.TotallyRealRoots.nu_le_of_princ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:41:28.655297+00:00
-- url     : https://prove2.me/submissions/53008e81-c6d6-4d2a-a006-1a3e2a90bc4f

import Definitions.hex_45.hex_1b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFormula
import Definitions.hex_51.hex_16.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_PrincTop
import Definitions.hex_ed.hex_52.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_NuFinite
import Theorems.hex_2c.hex_76.Thm_KStar_TotallyRealRoots_emultiplicity_pow_sub_one_odd
import Theorems.hex_51.hex_9e.Thm_KStar_TotallyRealRoots_le_nu_iff
import Theorems.hex_6b.hex_83.Thm_KStar_TotallyRealRoots_mem_princ
import Theorems.hex_d9.hex_fa.Thm_KStar_TotallyRealRoots_nu_two_of_odd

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
private theorem nf_nu_le {U : Subgroup ℤ_[l]ˣ} {u : ℤ_[l]ˣ} (hu : u ∈ U) (tr : ℕ) :
    nu l U tr ≤ emultiplicity (l : ℤ_[l]) ((u : ℤ_[l]) ^ tr - 1) := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  rw [le_nu_iff] at hn
  exact le_emultiplicity_of_pow_dvd (hn u hu)
private theorem nf_exists_unit {a : ℕ} (ha : 1 ≤ a) :
    ∃ u : ℤ_[l]ˣ, (u : ℤ_[l]) - 1 = (l : ℤ_[l]) ^ a := by
  have h : IsUnit (1 + (l : ℤ_[l]) ^ a) := by
    by_contra hn
    have h1 : ‖1 + (l : ℤ_[l]) ^ a‖ < 1 := PadicInt.not_isUnit_iff.mp hn
    rw [PadicInt.norm_lt_one_iff_dvd] at h1
    have h2 : (l : ℤ_[l]) ∣ (l : ℤ_[l]) ^ a := dvd_pow_self _ (by omega)
    exact PadicInt.prime_p.not_dvd_one ((dvd_add_left h2).mp h1)
  exact ⟨h.unit, by simp⟩
private theorem nf_mem_princ {a s : ℕ} (h : s ≤ a) {u : ℤ_[l]ˣ}
    (hu : (u : ℤ_[l]) - 1 = (l : ℤ_[l]) ^ a) : u ∈ princ l s := by
  rw [mem_princ, hu]
  exact pow_dvd_pow _ h
private theorem nf_emult {a : ℕ} {u : ℤ_[l]ˣ} (hu : (u : ℤ_[l]) - 1 = (l : ℤ_[l]) ^ a) :
    emultiplicity (l : ℤ_[l]) ((u : ℤ_[l]) - 1) = a := by
  rw [hu, emultiplicity_pow_self_of_prime PadicInt.prime_p]
end KStar.TotallyRealRoots
end

set_option autoImplicit false
open KStar KStar.TotallyRealRoots
variable {l : ℕ} [Fact l.Prime]
namespace KStar.TotallyRealRoots
theorem _root_.solution {U : Subgroup ℤ_[l]ˣ} {s tr : ℕ} (h : princ l s ≤ U) (htr : Odd tr) :
    nu l U tr ≤ ((max 1 s + padicValNat l tr : ℕ) : ℕ∞) := by
  obtain ⟨u, hu⟩ := nf_exists_unit (l := l) (le_max_left 1 s)
  have hm : u ∈ U := h (nf_mem_princ (le_max_right 1 s) hu)
  by_cases hl : l = 2
  · subst hl
    rw [(nu_two_of_odd U htr).1]
    have := nf_nu_le hm 1
    rw [pow_one, nf_emult hu] at this
    exact this.trans (by exact_mod_cast Nat.le_add_right _ _)
  · have h1 : (l : ℤ_[l]) ∣ (u : ℤ_[l]) - 1 := by
      rw [hu]
      exact dvd_pow_self _ (by omega)
    have := nf_nu_le hm tr
    rw [emultiplicity_pow_sub_one_odd hl h1, nf_emult hu,
      ← padicValNat_eq_emultiplicity htr.pos.ne'] at this
    rw [Nat.cast_add]
    exact this
end KStar.TotallyRealRoots
