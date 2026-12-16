-- Prove2me | Definitions.hex_3a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabiliserGeneratedDiagAntidiag
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLatticeStabiliserGeneratedDiagAntidiag
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:47:55.209737+00:00
-- url     : https://prove2.me/theorems/3a18bb74-2115-545e-91c9-5a3cb8a495d7
-- title:
--   Inert Place Lattice Stabiliser Generated Diag Antidiag
-- statement:
--   Definitions and structural lemmas for Inert Place Lattice Stabiliser Generated Diag Antidiag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceLatticeStabiliserGeneratedDiagAntidiag.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_cf.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCellStatement
import Definitions.hex_f2.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalStabiliserMulMemBigCellInertStatement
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
noncomputable section
namespace GlobalTheory.DblVac
end GlobalTheory.DblVac


