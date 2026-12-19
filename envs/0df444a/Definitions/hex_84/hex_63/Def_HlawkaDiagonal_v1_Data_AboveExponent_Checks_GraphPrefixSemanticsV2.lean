-- Prove2me | Definitions.hex_84.hex_63.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_GraphPrefixSemanticsV2
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_GraphPrefixSemanticsV2
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T14:32:22.720269+00:00
-- url     : https://prove2.me/theorems/84639ebe-a391-519a-aaa7-5da07300a3ab
-- title:
--   Arithmetic checker interface: GraphPrefixSemanticsV2
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemanticsV2. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/GraphPrefixSemanticsV2.lean; Git blob a4aec1d9780cdb18ccf165e3075276dd3dd05486; source SHA-256 ccacafd30b45b236fb1b712841acdfba58c5b79cbf656e64a4d52eb0fae1bb82; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_41.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceEncodingEquality
import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval VaryingPowerTrace ArithmeticGraph SourceTemplate

def endpointFree : Operation → Bool
  | .endpoint _ _ => false
  | _ => true

def eraseNode (node : Node) : Node := ⟨erasePowerWitnesses node.operation, ⟨0,0⟩⟩

def shapeCheck (nodes reference : List Node) : Bool :=
  nodes.all (fun node => endpointFree node.operation) &&
    (reference.all (fun node => endpointFree node.operation) &&
      decide (nodes.map eraseNode = reference.map eraseNode))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics


