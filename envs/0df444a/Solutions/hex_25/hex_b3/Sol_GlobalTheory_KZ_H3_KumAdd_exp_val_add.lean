-- Prove2me | solution 1 for GlobalTheory.KZ.H3.KumAdd.exp_val_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:18.488977+00:00
-- url     : https://prove2.me/submissions/4fcf7880-f348-47aa-a14d-838d29903a83

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_09.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowPropertiesStatement
import Definitions.hex_b3.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicGermPropertiesStatement
import Definitions.hex_fd.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelAddZeroCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.KumAdd
namespace GlobalTheory.KZ.H3.KumAdd
theorem _root_.solution {m : ℕ} [NeZero m] (x y : ZMod m) :
    Complex.exp (2 * Real.pi * Complex.I * (((x + y).val : ℕ) : ℂ) / (m : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℕ) : ℂ) / (m : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (m : ℂ)) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hs := Nat.mod_add_div (x.val + y.val) m
  rw [ZMod.val_add, ← Complex.exp_add]
  have key : 2 * Real.pi * Complex.I * (x.val : ℂ) / (m : ℂ) + 2 * Real.pi * Complex.I * (y.val : ℂ) / (m : ℂ) =
      2 * Real.pi * Complex.I * (((x.val + y.val) % m : ℕ) : ℂ) / (m : ℂ) +
        (((x.val + y.val) / m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hc : (((x.val + y.val) % m : ℕ) : ℂ) + (m : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ) = (x.val : ℂ) + (y.val : ℂ) := by
      exact_mod_cast hs
    calc 2 * Real.pi * Complex.I * (x.val : ℂ) / (m : ℂ) + 2 * Real.pi * Complex.I * (y.val : ℂ) / (m : ℂ)
        = 2 * Real.pi * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (m : ℂ) := by ring
      _ = 2 * Real.pi * Complex.I * ((((x.val + y.val) % m : ℕ) : ℂ) + (m : ℂ) * (((x.val + y.val) / m : ℕ) : ℂ)) /
            (m : ℂ) := by rw [hc]
      _ = _ := by field_simp <;> ring
  rw [key, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
end GlobalTheory.KZ.H3.KumAdd
