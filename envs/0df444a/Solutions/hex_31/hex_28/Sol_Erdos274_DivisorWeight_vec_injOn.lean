-- Prove2me | solution 1 for Erdos274.DivisorWeight.vec_injOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:35.347883+00:00
-- url     : https://prove2.me/submissions/25788110-2185-461c-878b-a318ac4f176b

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Theorems.hex_a4.hex_78.Thm_Erdos274_DivisorWeight_prod_pow_vec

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
omit [Fintype ι]
namespace Erdos274.DivisorWeight
theorem _root_.solution [Finite ι] {a b : ℕ} (ha : Smooth q a) (hb : Smooth q b)
    (h : vec q a = vec q b) : a = b := by
  have := Fintype.ofFinite ι
  rw [← prod_pow_vec hq hqi ha, ← prod_pow_vec hq hqi hb, h]
end Erdos274.DivisorWeight
