-- Prove2me | Definitions.hex_3e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordImaginaryPart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordImaginaryPart
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:54:37.113528+00:00
-- url     : https://prove2.me/theorems/3e926d31-aaa5-5c0a-aee2-3006479b5586
-- title:
--   Unipotent Coord Imaginary Part
-- statement:
--   Definitions and structural lemmas for Unipotent Coord Imaginary Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordImaginaryPart.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_f4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicComplementDetNonzeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)


