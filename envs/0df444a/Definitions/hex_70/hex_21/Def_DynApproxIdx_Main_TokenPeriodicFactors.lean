-- Prove2me | Definitions.hex_70.hex_21.Def_DynApproxIdx_Main_TokenPeriodicFactors
-- name    : DynApproxIdx_Main_TokenPeriodicFactors
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:49:33.458977+00:00
-- url     : https://prove2.me/theorems/7021ff4d-1b54-51fb-b5c9-dd980ebdb36d
-- title:
--   Periodic factors from an actual parse-token scan
-- statement:
--   One left-to-right pass over physical tokens forms even factors from the selected generator and odd factors from other symbols, with both boundary cuts represented explicitly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, pp. 39–40, original lines 1577–1586. The periodic decomposition of genuine mixed parse hats.

import Definitions.hex_4e.hex_7d.Def_DynApproxIdx_Main_SingleSymbolHat
import Definitions.hex_44.hex_f9.Def_DynApproxIdx_Main_Periodic

namespace DynApproxIdx.Main

/-- Read one physical parse layer from left to right. A token equal to the
chosen symbol contributes `arity` whole primitive words to the current even
factor. Every other token becomes its own odd factor. The initial raw suffix
and final raw prefix allow partially covered boundary tokens. -/
def tokenPeriodicFactors (x : ParseSymbol) (Q : List ℕ) (arity : ℕ) (trailing : List ℕ) :
    List ℕ → ℕ → List ParseSymbol → List (List ℕ)
  | leading,n,[] => [leading++qpow Q n++trailing]
  | leading,n,y::ys => if y=x then tokenPeriodicFactors x Q arity trailing leading (n+arity) ys
    else (leading++qpow Q n)::y.spell::tokenPeriodicFactors x Q arity trailing [] 0 ys

end DynApproxIdx.Main


