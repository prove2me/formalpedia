-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.zpow_sub_one_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:47.441395+00:00
-- url     : https://prove2.me/submissions/b05640fa-04a4-49ad-a51b-06706f93b06f

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution {ℓ : ℕ} [Fact ℓ.Prime] (w : ℤ_[ℓ]ˣ) (i : ℤ) :
    (w : ℤ_[ℓ]) - 1 ∣ ((w ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
  have hn : ∀ n : ℕ, (w : ℤ_[ℓ]) - 1 ∣ ((w ^ n : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
    intro n
    rw [Units.val_pow_eq_pow_val]
    simpa using sub_dvd_pow_sub_pow (w : ℤ_[ℓ]) 1 n
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · simpa using hn n
  · obtain ⟨q, hq⟩ := hn n
    refine ⟨-(((w ^ n)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * q, ?_⟩
    have e1 : ((w ^ (-(n : ℤ)) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (((w ^ n)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by simp
    have e2 : (((w ^ n)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ((w ^ n : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = 1 := by
      rw [← Units.val_mul]; simp
    rw [e1]
    calc (((w ^ n)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1
        = -(((w ^ n)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (((w ^ n : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) := by
          rw [mul_sub, neg_mul, e2]; ring
      _ = ((w : ℤ_[ℓ]) - 1) * (-(((w ^ n)⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * q) := by rw [hq]; ring
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
