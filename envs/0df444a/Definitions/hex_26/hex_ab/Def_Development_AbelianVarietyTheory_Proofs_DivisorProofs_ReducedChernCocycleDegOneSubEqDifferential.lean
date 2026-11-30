-- Prove2me | Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedChernCocycleDegOneSubEqDifferential
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedChernCocycleDegOneSubEqDifferential
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T01:44:50.919635+00:00
-- url     : https://prove2.me/theorems/26ab3b09-f3d5-58b6-bc86-4904c03f5f2c
-- title:
--   Reduced Chern Cocycle Deg One Sub Eq Differential
-- statement:
--   Definitions and structural lemmas for Reduced Chern Cocycle Deg One Sub Eq Differential, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReducedChernCocycleDegOneSubEqDifferential.lean

import Mathlib
import Definitions.hex_89.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CorrFamAddTwo
import Definitions.hex_75.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientReductionFirstChernClassTateTwistAltI
import Definitions.hex_b4.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectRestrictionStatement
import Definitions.hex_67.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerReductionChernDefectRestrictStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKummerTorsorSplittingKummerTorsorSplittingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace GlobalTheory.EtC.RedChern
end GlobalTheory.EtC.RedChern


