-- Prove2me | solution 1 for SumsDifferences.NonShannon.restr_tup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:20:45.492127+00:00
-- url     : https://prove2.me/submissions/1896bc5a-ea19-43c5-ad58-8ce44a5cbdff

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
omit [DecidableEq G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {n : ℕ} (v : Fin n → ι → G) {S T : Finset (Fin n)} (h : S ⊆ T) (i : ι) :
    restr S (tup v T i) = tup v S i := by
  funext j; simp only [restr, tup]
  split_ifs with h1 h2 <;> first | rfl | exact absurd (h h1) h2
end SumsDifferences.NonShannon
