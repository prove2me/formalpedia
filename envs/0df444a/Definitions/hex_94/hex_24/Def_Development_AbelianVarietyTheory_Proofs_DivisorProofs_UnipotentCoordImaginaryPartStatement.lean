-- Prove2me | Definitions.hex_94.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordImaginaryPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordImaginaryPartStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:56:56.192908+00:00
-- url     : https://prove2.me/theorems/9424c6cc-322f-5cb8-a628-b6238f214cf5
-- title:
--   Unipotent Coord Imaginary Part Statement
-- statement:
--   Definitions and structural lemmas for Unipotent Coord Imaginary Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentCoordImaginaryPartStatement.lean

import Mathlib
import Definitions.hex_3e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordImaginaryPart
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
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


