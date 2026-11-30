-- Prove2me | solution 1 for Scott1980.Neighborhood.ComputableBisection.negIdxFromBisection_congr
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T00:10:21.310049+00:00
-- url     : https://prove2.me/submissions/c389d5b5-692d-4019-a5d5-12a906ac691c

import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
open Scott1980.Neighborhood.ComputableBisection
variable {α γ : Type*} {V : NeighborhoodSystem α} {W : NeighborhoodSystem γ}
  (P : ComputablePresentation V) (hDiff : IsComputableDiff P)
  {Q : ComputablePresentation W} (B : ComputableBisection Q) (hWnomin : W.NoMinimal)
variable {n n' k k' m m' : ℕ}

theorem solution (hpos : V.IsPositive) (hnomin : V.NoMinimal)
    (hdiffClosed : V.DiffClosed) (hn : P.X n = P.X n') (hk : P.X k = P.X k')
    (hm : Q.X m = Q.X m') :
    Q.X (negIdxFromBisection P hDiff B n m k) = Q.X (negIdxFromBisection P hDiff B n' m' k') := by
  unfold negIdxFromBisection
  rw [emptyInterDec_congr P hpos hnomin hn hk, emptyDiffDec_congr P hDiff hdiffClosed hnomin hn hk]
  have h1 : emptyInterDec P (Nat.pair n' k') = 0 ∨ emptyInterDec P (Nat.pair n' k') = 1 :=
    by have := emptyInterDec_le_one P (Nat.pair n' k'); omega
  have h2 : emptyDiffDec P hDiff (Nat.pair n' k') = 0 ∨
      emptyDiffDec P hDiff (Nat.pair n' k') = 1 :=
    by have := emptyDiffDec_le_one P hDiff (Nat.pair n' k'); omega
  rcases h1 with he1 | he1 <;> rcases h2 with he2 | he2 <;> simp [he1, he2]
  · exact B.right_congr m m' hm
  · exact hm
  · exact hm
  · exact hm
