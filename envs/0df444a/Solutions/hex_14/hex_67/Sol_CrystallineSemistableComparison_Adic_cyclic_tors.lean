-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.cyclic_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:51:31.365895+00:00
-- url     : https://prove2.me/submissions/38f69e41-a39d-448d-8e34-aceb24e84e0b

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
import Theorems.hex_18.hex_f4.Thm_CrystallineSemistableComparison_Adic_pow_of_smul
import Theorems.hex_6f.hex_a3.Thm_CrystallineSemistableComparison_Adic_l_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Adic
variable {l : ℕ} [Fact l.Prime]
variable {M : Type*} [AddCommGroup M] [Module ℤ_[l] M]
namespace CrystallineSemistableComparison.Adic
theorem _root_.solution (g : M) (hg : ∀ x : M, ∃ c : ℤ_[l], x = c • g) :
    ∃ N : ℕ, ∀ t : M, (∃ n : ℕ, (l : ℤ_[l]) ^ n • t = 0) → (l : ℤ_[l]) ^ N • t = 0 := by
  by_cases h0 : ∃ n : ℕ, (l : ℤ_[l]) ^ n • g = 0
  · obtain ⟨N, hN⟩ := h0
    refine ⟨N, fun t _ => ?_⟩
    obtain ⟨c, rfl⟩ := hg t
    rw [smul_comm, hN, smul_zero]
  · refine ⟨0, fun t ⟨n, hn⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := hg t
    rw [smul_smul] at hn
    by_cases hc : (l : ℤ_[l]) ^ n * c = 0
    · have : c = 0 := by
        rcases mul_eq_zero.1 hc with h | h
        · exact absurd h (pow_ne_zero _ l_ne_zero)
        · exact h
      simp [this]
    · exact absurd (pow_of_smul hc hn) h0
end CrystallineSemistableComparison.Adic
