-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.pow_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:41:50.299115+00:00
-- url     : https://prove2.me/submissions/08023292-7859-47f6-9e05-7c9c62395b4e

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall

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
theorem _root_.solution {N : Type*} [AddCommGroup N] [Module ℤ_[l] N] {c : ℤ_[l]} (hc : c ≠ 0) {y : N}
    (h : c • y = 0) : ∃ n : ℕ, (l : ℤ_[l]) ^ n • y = 0 := by
  obtain ⟨u, v, hu⟩ : ∃ (u : ℤ_[l]ˣ) (v : ℕ), c = u * (l : ℤ_[l]) ^ v := ⟨_, _, PadicInt.unitCoeff_spec hc⟩
  subst hu
  refine ⟨v, ?_⟩
  have h2 : ((u⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * (u * (l : ℤ_[l]) ^ v) = (l : ℤ_[l]) ^ v := by
    rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [← h2, mul_smul, h, smul_zero]
end CrystallineSemistableComparison.Adic
