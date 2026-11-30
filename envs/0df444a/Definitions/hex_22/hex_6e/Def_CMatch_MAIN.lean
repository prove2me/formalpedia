-- Prove2me | Definitions.hex_22.hex_6e.Def_CMatch_MAIN
-- name    : CMatch_MAIN
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:47:51.029348+00:00
-- url     : https://prove2.me/theorems/226eb019-f0e2-5a9e-8b47-4c8f77c64de3
-- title:
--   Catalytic matching: main theorem assembly
-- statement:
--   Assembles all layers (compiler, engine, oracles, rank, improvement search, Phase 1, Phase 2, top level) into `maximum_matching_final : InCLP graphDomain maximumMatchingRelation`. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_31.hex_24.Def_CMatch_FINAL
import Definitions.hex_8c.hex_aa.Def_CMatch_MATH2
import Definitions.hex_ea.hex_a8.Def_CMatch_P2C

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
theorem zfP2_ok : P2OK (mkP2 zfL zfE zfR (ent1 zfL) (ent2 zfL) zfI) :=
  mkP2_ok zfL zfE zfR (ent1 zfL) (ent2 zfL) zfI libOK zfE_ok zfR_ok zfO_ok zfI_ok bridge1
    (phase2Dichotomy pfFacts) tdegViaEval detPolyBound selfRedCorrect twoNuEqIffPM dummyHasPM
theorem maximum_matching_final : InCLP graphDomain maximumMatchingRelation :=
  final_of _ zfP2_ok
end CatalyticMatching.Impl
end


