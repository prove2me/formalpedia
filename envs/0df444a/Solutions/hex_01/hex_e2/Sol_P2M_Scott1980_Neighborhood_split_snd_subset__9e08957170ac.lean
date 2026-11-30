-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_split_snd_subset__9e08957170ac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:14:27.180951+00:00
-- url     : https://prove2.me/submissions/22a00368-bd72-487e-a8dd-12dc041eb652

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution {α γ : Type*} {E : NeighborhoodSystem γ}
    {split : Set α → Set γ → Set α → Set γ × Set γ} (hsplit : SplitSpec' E split)
    {A : Set α} {B : Set γ} (hAB : A = ∅ ↔ B = ∅) (hBE : B = ∅ ∨ E.mem B) (Xn : Set α) :
    (split A B Xn).2 ⊆ B :=
  Set.subset_union_right.trans_eq (hsplit hAB hBE Xn).2.2.2.2.1
end Scott1980.Neighborhood
