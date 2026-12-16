-- Prove2me | Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalStabiliserMulMemBigCellInert
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalStabiliserMulMemBigCellInert
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:17:54.225836+00:00
-- url     : https://prove2.me/theorems/2f26571c-995e-5e81-8b23-ac930a14d17e
-- title:
--   Exists Diagonal Stabiliser Mul Mem Big Cell Inert
-- statement:
--   Definitions and structural lemmas for Exists Diagonal Stabiliser Mul Mem Big Cell Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDiagonalStabiliserMulMemBigCellInert.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_e6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmissibleIsUnitDetLocalInvolutionStatement
import Definitions.hex_18.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceBigCellStabiliserOfLocalRingBigCellLemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
namespace GlobalTheory.DblVac
end GlobalTheory.DblVac


