-- Prove2me | Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenCompatibleStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:02:07.48164+00:00
-- url     : https://prove2.me/theorems/8ac59c80-fa2e-51c9-b0a2-10bc5a4adf95
-- title:
--   Adapted Models Eigen Compatible Statement
-- statement:
--   Definitions and structural lemmas for Adapted Models Eigen Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedModelsEigenCompatibleStatement.lean

import Mathlib
import Definitions.hex_b9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedModelsEigenCompatible
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


