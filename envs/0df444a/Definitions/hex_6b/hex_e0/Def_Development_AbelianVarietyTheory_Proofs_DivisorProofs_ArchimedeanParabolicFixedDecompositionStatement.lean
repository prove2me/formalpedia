-- Prove2me | Definitions.hex_6b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanParabolicFixedDecompositionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanParabolicFixedDecompositionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:44.803036+00:00
-- url     : https://prove2.me/theorems/6be02cff-17bd-586e-8717-8e64dc8d461d
-- title:
--   Archimedean Parabolic Fixed Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Parabolic Fixed Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanParabolicFixedDecompositionStatement.lean

import Mathlib
import Definitions.hex_54.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanParabolicFixedDecomposition
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)


