-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:45.306907+00:00
-- url     : https://prove2.me/submissions/b3d4cd93-f0c8-47e2-a748-1e8a5f718a19

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {n : ℕ} (s : Finset ι) (p : ι → ℝ) (v : Fin n → ι → G) (S : Finset (Fin n)) :
    HS s p v S = pushEntropy s p (tup v S) := rfl
end SumsDifferences.NonShannon
