-- Prove2me | Definitions.hex_05.hex_89.Def_DynApproxIdx_Main_QuerySchedule_PassPrefix
-- name    : DynApproxIdx_Main_QuerySchedule_PassPrefix
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T23:58:19.388006+00:00
-- url     : https://prove2.me/theorems/05891e84-5837-5798-972f-e612104c4c87
-- title:
--   The finite prefix of a parse schedule consumed at a given level count
-- statement:
--   A parse schedule is a function from pass index to compression pass: even indices are
--   run compressions, odd indices are shared half compressions. The native semantic level recursion for
--   a text of level count $H$ consumes exactly the first $H$ passes, in order, as a finite list. This
--   definition supplies that prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Level-wise recompression of the fixed-scale parse.

/-
The finite prefix of a parse schedule that the native semantic level recursion consumes.
-/
import Definitions.hex_35.hex_93.Def_DynApproxIdx_Main_FragmentCover

namespace DynApproxIdx.Main.QuerySchedule

/-- The first `H` passes of a parse schedule, as an explicit list. -/
def passPrefix (ops : ℕ → FragmentPass) (H : ℕ) : List FragmentPass :=
  (List.range H).map ops

end DynApproxIdx.Main.QuerySchedule


