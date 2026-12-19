-- Prove2me | Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
-- name    : DerivativeChainPrivate_SepticSqrtAlgebra
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:50:29.487069+00:00
-- url     : https://prove2.me/theorems/e668e6fb-7ede-4b72-88c0-edc85c18e60d
-- title:
--   Finite polynomial norm bound for branch constructors
-- statement:
--   The finite polynomial norm estimate follows from the triangle inequality and the norm of a power, with the nonnegative containing-radius hypothesis retained.
--
--   Formalization Note. The exact statement types used inside the definition bundle are:
--
--   ```lean
--   DerivativeChainPrivate.norm_real_power_sum_le : ∀ {n : ℕ} (c : Fin n → ℝ) (u : ℂ) (R : ℝ), 0 ≤ R → ‖u‖ ≤ R → ‖∑ i, ↑(c i) * u ^ ↑i‖ ≤ ∑ i, |c i| * R ^ ↑i
--   ```
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/higher_powers/Source/SepticSqrtAlgebra.lean#L28-L37

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations


set_option autoImplicit false
namespace DerivativeChainPrivate
open scoped BigOperators















theorem norm_real_power_sum_le {n : ℕ} (c : Fin n → ℝ) (u : ℂ) (R : ℝ)
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) :
    ‖∑ i : Fin n, (c i:ℂ)*u^i.val‖ ≤ ∑ i : Fin n, |c i| *R^i.val := by
  calc
    _ ≤ ∑ i : Fin n, ‖(c i:ℂ)*u^i.val‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      gcongr











end DerivativeChainPrivate


