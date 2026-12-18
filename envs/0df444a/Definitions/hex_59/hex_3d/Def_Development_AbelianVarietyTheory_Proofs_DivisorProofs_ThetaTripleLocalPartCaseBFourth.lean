-- Prove2me | Definitions.hex_59.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBFourth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTripleLocalPartCaseBFourth
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T11:57:41.09656+00:00
-- url     : https://prove2.me/theorems/593d1839-fae7-5bd8-8571-9d29b6b08763
-- title:
--   Theta Triple Local Part Case BFourth
-- statement:
--   Definitions and structural lemmas for Theta Triple Local Part Case BFourth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTripleLocalPartCaseBFourth.lean

import Mathlib
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeLin
import Definitions.hex_12.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorMulOfPrintsStatement
import Definitions.hex_c5.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilActionCompatibilityStatement
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarMemIdelesAtOfIsLevi
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriple
import Definitions.hex_ae.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvLocOpComm
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK.ConeLinLevi
end GlobalTheory.ThK.ConeLinLevi
end


