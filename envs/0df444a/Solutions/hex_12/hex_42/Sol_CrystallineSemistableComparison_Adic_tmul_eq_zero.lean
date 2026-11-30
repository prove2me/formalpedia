-- Prove2me | solution 1 for CrystallineSemistableComparison.Adic.tmul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:30:53.354712+00:00
-- url     : https://prove2.me/submissions/ff9a016e-1005-4241-9745-67b9a76faba1

import Mathlib
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
import Theorems.hex_18.hex_f4.Thm_CrystallineSemistableComparison_Adic_pow_of_smul
import Theorems.hex_6f.hex_a3.Thm_CrystallineSemistableComparison_Adic_l_ne_zero
import Theorems.hex_f7.hex_19.Thm_CrystallineSemistableComparison_Adic_isLoc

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
theorem _root_.solution (x : M) : (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] x = 0 ↔ ∃ n : ℕ, (l : ℤ_[l]) ^ n • x = 0 := by
  have hL := isLoc (l := l) (M := M)
  have e := IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[l]) (TensorProduct.mk ℤ_[l] ℚ_[l] M 1) (m := x)
  rw [TensorProduct.mk_apply] at e
  rw [e]
  constructor
  · rintro ⟨s, hs⟩
    exact pow_of_smul (nonZeroDivisors.ne_zero s.2) hs
  · rintro ⟨n, hn⟩
    exact ⟨⟨_, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n l_ne_zero)⟩, hn⟩
end CrystallineSemistableComparison.Adic
