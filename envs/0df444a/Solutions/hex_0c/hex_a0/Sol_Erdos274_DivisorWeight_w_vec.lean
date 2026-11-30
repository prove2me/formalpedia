-- Prove2me | solution 1 for Erdos274.DivisorWeight.w_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:44.034157+00:00
-- url     : https://prove2.me/submissions/2cdd5efb-01f4-4f68-96c5-f0300a704e1d

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_a4.hex_78.Thm_Erdos274_DivisorWeight_prod_pow_vec
public import Theorems.hex_47.hex_d6.Thm_Erdos274_DivisorWeight_w_ratio

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
variable [Fintype ι]
variable (hq : ∀ i, (q i).Prime)
include hq
variable (hqi : Function.Injective q)
include hqi
namespace Erdos274.DivisorWeight
theorem _root_.solution {d : ℕ} (hd : Smooth q d) :
    w (ratio q) (vec q d) = ((((d : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [w_ratio, prod_pow_vec hq hqi hd]
end Erdos274.DivisorWeight
