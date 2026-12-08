-- Prove2me | Definitions.hex_fa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLeviStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLeviStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T00:12:43.969993+00:00
-- url     : https://prove2.me/theorems/fa5e3aa9-488d-572b-9ee2-4cbf3a2170de
-- title:
--   Iwasawa Decomposition Unipotent Levi Statement
-- statement:
--   Definitions and structural lemmas for Iwasawa Decomposition Unipotent Levi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompositionUnipotentLeviStatement.lean

import Mathlib
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLevi
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)


