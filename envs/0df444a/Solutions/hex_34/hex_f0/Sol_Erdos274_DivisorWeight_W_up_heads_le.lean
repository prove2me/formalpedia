-- Prove2me | solution 1 for Erdos274.DivisorWeight.W_up_heads_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:25.469728+00:00
-- url     : https://prove2.me/submissions/cb30fb11-e3bc-4962-8785-2828288210d9

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_f5.hex_0a.Thm_Erdos274_DivisorWeight_W_up_heads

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
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi
namespace Erdos274.DivisorWeight
theorem _root_.solution {n N : ℕ} (hn : Smooth q n) (H : Finset ℕ) (hH : ∀ h ∈ H, h ∣ n)
    (hμ : divisorMass (H.image (n / ·)) ≤ N) :
    W (ratio q) (up (H.image (vec q) : Set (ι → ℕ))) ≤ (PiN q : ℝ≥0∞) * N / n := by
  rw [W_up_heads hq hqi hn H hH]
  gcongr
end Erdos274.DivisorWeight
