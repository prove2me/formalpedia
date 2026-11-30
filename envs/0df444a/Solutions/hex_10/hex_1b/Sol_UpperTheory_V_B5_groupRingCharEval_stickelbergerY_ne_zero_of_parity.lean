-- Prove2me | solution 1 for UpperTheory.V.B5.groupRingCharEval_stickelbergerY_ne_zero_of_parity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:32.094142+00:00
-- url     : https://prove2.me/submissions/78b09492-b27a-4073-869e-a3bb94b83dfd

import Definitions.hex_c1.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Chitheta
import Definitions.hex_b0.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BNzC
import Definitions.hex_fa.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_BLprim
import Definitions.hex_f2.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Primlevel
import Definitions.hex_62.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_GroupRingCharEvalStickelbergerYNeZeroOfParity
import Theorems.hex_28.hex_72.Thm_UpperTheory_V_B5_groupRingCharEval_stickelbergerY_eq_euler_mul_genBernoulli
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_1a.hex_ac.Thm_UpperTheory_V_Bern_b_nzC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.dirOf_unit



set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
namespace UpperTheory.V.B5
theorem _root_.solution :
    ∀ {N : ℕ} [NeZero N] {Γ : Type} [CommGroup Γ] (π : (ZMod N)ˣ →* Γ) (χ : Γ →* ℂˣ) (a : ℕ) (ha : a.Coprime N) (k : ℕ), 2 ≤ N → 2 ≤ a → 2 ≤ k → ((χ (π (-1)) : ℂˣ) : ℂ) = (-1) ^ k → ev ℚ χ (yEl k a ha π) ≠ 0 := by
  intro N _ Γ _ π χ a ha k hN h2a hk hs
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpar : dirOf π χ (-1) = (-1) ^ k := by
    have := dirOf_unit π χ (-1)
    rw [map_inv, Units.val_inv_eq_inv_val, hs, Units.val_neg, Units.val_one] at this
    rw [this, ← inv_pow, inv_neg, inv_one]
  rw [groupRingCharEval_stickelbergerY_eq_euler_mul_genBernoulli π χ a ha k hN]
  refine mul_ne_zero (fun h => ?_) (div_ne_zero (neg_ne_zero.2 ((b_nzC _ k (by omega) hpar).2 hk)) hk0)
  have h1 : ‖dirOf π χ (a : ZMod N)‖ = 1 := by
    rw [← ZMod.coe_unitOfCoprime a ha]; exact DirichletCharacter.unit_norm_eq_one _ _
  have h2 := congrArg norm (sub_eq_zero.1 h)
  rw [norm_one, norm_mul, h1, norm_pow, Complex.norm_natCast, mul_one] at h2
  have h3 : 1 < a ^ k := Nat.one_lt_pow (by omega) (by omega)
  exact h3.ne (by exact_mod_cast h2)
end UpperTheory.V.B5
