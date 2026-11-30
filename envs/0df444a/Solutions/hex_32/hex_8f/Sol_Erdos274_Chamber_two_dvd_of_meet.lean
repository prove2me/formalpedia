-- Prove2me | solution 1 for Erdos274.Chamber.two_dvd_of_meet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:48.849795+00:00
-- url     : https://prove2.me/submissions/78e759ab-94c9-4890-9578-859afee9e962

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Theorems.hex_f2.hex_9f.Thm_Erdos274_Chamber_dvd_of_meet_of_prime_pow
public import Theorems.hex_dd.hex_c3.Thm_Erdos274_Chamber_orderOf_two_ne_zero

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
namespace Erdos274.Chamber
theorem _root_.solution {j k : κ} {δ : G ⧸ F} (hj : loc C F j = 2 ^ orderOf (2 : ZMod 7))
    (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) : 2 ∣ loc C F k :=
  dvd_of_meet_of_prime_pow C F Nat.prime_two orderOf_two_ne_zero hj hδj hδk
end Erdos274.Chamber
