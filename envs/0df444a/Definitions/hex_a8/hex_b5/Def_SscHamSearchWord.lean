-- Prove2me | Definitions.hex_a8.hex_b5.Def_SscHamSearchWord
-- name    : SscHamSearchWord
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:12.126767+00:00
-- url     : https://prove2.me/theorems/a8b5be89-0f5c-5a80-9514-563918c2cc00
-- title:
--   Binary fields for Hamiltonicity membership queries
-- statement:
--   Active-vertex colors and an alternate edge set are encoded by fixed-width little-endian fields. A parser decodes their numerical values and preserves a trailing bitstream.

import Definitions.hex_31.hex_0d.Def_SscHamDecision
import Definitions.hex_9b.hex_b7.Def_SscCounter
import Mathlib.Data.Finset.Sort

namespace Ssc.HamCuts

def bitField (w x : ℕ) : List Bool := (List.finRange w).map (fun i=>x.testBit i.val)

def packedFields (w : ℕ) (values : List ℕ) : List Bool := values.flatMap (bitField w)

def readFields (w : ℕ) : ℕ → List Bool → List ℕ × List Bool
  | 0, raw => ([],raw)
  | k+1, raw =>
    let rest := readFields w k (raw.drop w)
    (bitsValue (raw.take w)::rest.1,rest.2)

def colorValues {n : ℕ} (U : Finset (Fin n)) (color : U→U) : List ℕ :=
  (List.finRange U.card).map (fun i => ((color (U.orderIsoOfFin rfl i)).val).val)

def edgeValues {m : ℕ} (T : Finset (Fin m)) : List ℕ := (T.sort (·≤·)).map Fin.val

def searchWord {m n : ℕ} (U : Finset (Fin n)) (color : U→U) (T : Finset (Fin m)) : List Bool :=
  packedFields (n.log2+1) (colorValues U color) ++ packedFields (m.log2+1) (edgeValues T)

end Ssc.HamCuts


