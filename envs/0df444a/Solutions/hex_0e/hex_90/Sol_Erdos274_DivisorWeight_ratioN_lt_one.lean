-- Prove2me | solution 1 for Erdos274.DivisorWeight.ratioN_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:50.151623+00:00
-- url     : https://prove2.me/submissions/81f09834-b4c3-484c-8cc0-fb2318b3d465

module
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
public import Mathlib.Data.Nat.Totient
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.DivisorWeight
open Set ExpWeight ApexCharging GeometricShadow
open scoped ENNReal NNReal
variable {ι : Type*}
variable {q : ι → ℕ}
namespace Erdos274.DivisorWeight
theorem _root_.solution (hq : ∀ i, (q i).Prime) (i : ι) : ratioN q i < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (hq i).one_lt)
end Erdos274.DivisorWeight
