-- Prove2me | solution 1 for Erdos274.DivisorWeight.ratio_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:59.016005+00:00
-- url     : https://prove2.me/submissions/d37a3d4b-d556-4928-8156-4fab23f3b5f7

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
theorem _root_.solution (i : ι) : ratio q i ≠ ⊤ := ENNReal.coe_ne_top
end Erdos274.DivisorWeight
