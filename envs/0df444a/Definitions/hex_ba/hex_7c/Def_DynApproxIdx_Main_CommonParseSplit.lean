-- Prove2me | Definitions.hex_ba.hex_7c.Def_DynApproxIdx_Main_CommonParseSplit
-- name    : DynApproxIdx_Main_CommonParseSplit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:43:51.60259+00:00
-- url     : https://prove2.me/theorems/ba7c4eda-0d7e-5bf8-80d9-77fa448617c7
-- title:
--   Actual token endpoints in the shared parse layers of a pattern and text
-- statement:
--   An actual token with a specified canonical symbol ending at a specified original-letter offset in a given parse layer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, construction of a stiffener solution in Lemma 7.14, original lines 1498–1516 and 1556–1559, pp. 37–38. An actual maximum-level aligned node and lossless edit-cost split.

import Definitions.hex_5c.hex_95.Def_DynApproxIdx_Main_PatternSplitNodes
import Definitions.hex_04.hex_74.Def_DynApproxIdx_Main_Strings

namespace DynApproxIdx.Main

/-- An actual layer token ending at an original letter offset. -/
def LayerTokenEnd (w : List ParseSymbol) (x : ParseSymbol) (offset : ℕ) : Prop :=
  ∃ p q, w=p++x::q ∧ (fragmentSpelling p).length+x.spell.length=offset

end DynApproxIdx.Main


