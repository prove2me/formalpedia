-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qe12.killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:35:46.670357+00:00
-- url     : https://prove2.me/submissions/84c38b68-0960-4812-9d18-284e7f1fa182

import Mathlib
import Definitions.hex_75.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Killed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qe12
theorem _root_.solution :
    ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (M : Type)
    [inst_1 : AddCommGroup M] [inst_2 : _root_.Module ℤ_[l] M] [Finite M],
    ∃ (r : ℕ), (0 : ℕ) < r ∧ ∀ (x : M), (↑l : ℤ_[l]) ^ r • x = (0 : M) := by
  intro l _ M _ _ _
  have hN : ((Nat.card M : ℕ) : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨((Nat.card M : ℕ) : ℤ_[l]).valuation + 1, Nat.succ_pos _, fun x => ?_⟩
  have h1 : ((Nat.card M : ℕ) : ℤ_[l]) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact card_nsmul_eq_zero'
  have h2 : ((PadicInt.unitCoeff hN : ℤ_[l]ˣ) : ℤ_[l]) •
      ((l : ℤ_[l]) ^ ((Nat.card M : ℕ) : ℤ_[l]).valuation • x) = 0 := by
    rw [← mul_smul, ← PadicInt.unitCoeff_spec hN]
    exact h1
  have h3 : (l : ℤ_[l]) ^ ((Nat.card M : ℕ) : ℤ_[l]).valuation • x = 0 :=
    ((PadicInt.unitCoeff hN).isUnit.smul_eq_zero).mp h2
  rw [pow_succ', mul_smul, h3, smul_zero]
end UpperTheory.Reformulated.B.Qe12
