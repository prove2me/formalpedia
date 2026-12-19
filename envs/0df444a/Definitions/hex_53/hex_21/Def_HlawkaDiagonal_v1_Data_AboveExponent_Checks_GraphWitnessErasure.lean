-- Prove2me | Definitions.hex_53.hex_21.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_GraphWitnessErasure
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_GraphWitnessErasure
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T14:32:27.989567+00:00
-- url     : https://prove2.me/theorems/5321a27e-ef6f-51f6-ad33-ebc3b0e2432a
-- title:
--   Arithmetic checker interface: GraphWitnessErasure
-- statement:
--   The exact rational data, witness types and computational interfaces from HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure. Only the audited required interface is exported; substantive certificate facts are separate theorem items.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/GraphWitnessErasure.lean; Git blob 14aa21625d19cc2c40512c3a89de7f2de607c476; source SHA-256 a8f2001e4fe087df5b467d2d104957bf2c33e253b3c81d31ff7689b37b653e35; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declaration types/data; mechanical module/public header, namespace/import and previously checked compatibility translations only.

import Definitions.hex_41.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceEncodingEquality
import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_a3.hex_a7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceTemplateDefinitions
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
open HlawkaSchatten.BelowExponent.Vertex

open RationalInterval VaryingPowerTrace ArithmeticGraph SourceTemplate

def eraseWitness (node : Node) : Node := ⟨erasePowerWitnesses node.operation, node.bounds⟩

def templateCheck (nodes reference : List Node) : Bool :=
  decide (nodes.map eraseWitness = reference)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure


