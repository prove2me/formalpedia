-- Prove2me | Definitions.hex_41.hex_ce.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceEncodingEquality
-- name    : HlawkaDiagonal_v1_Data_AboveExponent_Checks_SourceEncodingEquality
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-15T08:37:09.774561+00:00
-- url     : https://prove2.me/theorems/41cef5a6-b13c-5693-a274-1677001bcc8d
-- title:
--   Shared constructive equality for certificate data
-- statement:
--   Standard constructive equality instances for FixedPowerWitness, Operation and Node, shared by two certificate interfaces.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/SourceEncodingEquality.lean; Git blob dddb6a9a8e7a4f1bdea419e79195d115c523b235; source SHA-256 3a8ad937cf9f7a83a643b5cf372109a2d317d5cde5ef9ea1bd5a496099539c2a; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exactly the first three source constructive equality derivations, with type names qualified under HlawkaDiagonal_v1.

import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks

deriving instance DecidableEq for _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace.FixedPowerWitness
deriving instance DecidableEq for _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Operation
deriving instance DecidableEq for _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Node

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks


