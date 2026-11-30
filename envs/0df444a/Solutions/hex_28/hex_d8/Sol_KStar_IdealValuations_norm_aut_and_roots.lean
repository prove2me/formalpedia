-- Prove2me | solution 1 for KStar.IdealValuations.norm_aut_and_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:14:01.01975+00:00
-- url     : https://prove2.me/submissions/2227976e-ee3b-4681-9d99-14c2617cf598

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_7c.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRootCongruence
import Definitions.hex_e1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open KStar.TotallyRealRoots
namespace KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
private theorem lr_mem (x : PadicAlgCl l) : x ∈ lrO l ↔ ‖x‖ ≤ 1 := by
  rw [lrO, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, PadicAlgCl.valuation_coe]
  rfl
private theorem lr_max (x : lrO l) :
    x ∈ IsLocalRing.maximalIdeal (lrO l) ↔ ‖(x : PadicAlgCl l)‖ < 1 := by
  unfold lrO at x ⊢
  rw [Valuation.mem_maximalIdeal_iff, ← NNReal.coe_lt_coe, PadicAlgCl.valuation_coe]
  rfl
private theorem lr_res (x y : lrO l) :
    IsLocalRing.residue (lrO l) x = IsLocalRing.residue (lrO l) y ↔
      ‖(x : PadicAlgCl l) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, lr_max]
  rfl
private theorem lr_char : CharP (IsLocalRing.ResidueField (lrO l)) l := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
  rw [← map_natCast (IsLocalRing.residue (lrO l)), IsLocalRing.residue_eq_zero_iff, lr_max]
  have h := PadicAlgCl.norm_extends l (l : ℚ_[l])
  have h2 : ((l : lrO l) : PadicAlgCl l) = algebraMap ℚ_[l] (PadicAlgCl l) (l : ℚ_[l]) := by
    simp
  rw [h2]
  exact h.trans_lt Padic.norm_p_lt_one
private theorem lr_aut (g : Gal(PadicAlgCl l/ℚ_[l])) (x : PadicAlgCl l) : ‖g x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv g x).symm
private theorem lr_norm_root {m : ℕ} {ζ : PadicAlgCl l} (hm : ¬ l ∣ m) (h : ζ ^ m = 1) :
    ‖ζ‖ = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0).mp h1
end KStar.IdealValuations
end

set_option autoImplicit false
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
namespace KStar.IdealValuations
theorem _root_.solution :
    (∀ (g : Gal(PadicAlgCl l/ℚ_[l])) (x : PadicAlgCl l), ‖g x‖ = ‖x‖) ∧
      ∀ (m : ℕ) (ζ ζ' : PadicAlgCl l), ¬ l ∣ m → ζ ^ m = 1 → ζ' ^ m = 1 → ‖ζ - ζ'‖ < 1 →
        ζ = ζ' := by
  refine ⟨lr_aut, fun m ζ ζ' hm h h' hlt => ?_⟩
  by_contra hne
  have := lr_char (l := l)
  let a : lrO l := ⟨ζ, (lr_mem _).mpr (lr_norm_root hm h).le⟩
  let b : lrO l := ⟨ζ', (lr_mem _).mpr (lr_norm_root hm h').le⟩
  have hab : a - b ≠ 0 := fun hh => hne (congrArg Subtype.val (sub_eq_zero.mp hh))
  have ha : a ^ m = 1 := Subtype.ext h
  have hb : b ^ m = 1 := Subtype.ext h'
  have h1 := geom_sum₂_mul a b m
  rw [ha, hb, sub_self, mul_eq_zero_iff_right hab] at h1
  have h2 := congrArg (IsLocalRing.residue (lrO l)) h1
  have h3 := (lr_res a b).mpr hlt
  simp only [map_sum, map_mul, map_pow, map_zero, h3] at h2
  rw [geom_sum₂_self, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact hm ((CharP.cast_eq_zero_iff _ l m).mp h2)
  · have h4 := (lr_res b 0).mp (by rw [map_zero]; exact eq_zero_of_pow_eq_zero h2)
    simp only [b, ZeroMemClass.coe_zero, sub_zero, lr_norm_root hm h', lt_irrefl] at h4
end KStar.IdealValuations
