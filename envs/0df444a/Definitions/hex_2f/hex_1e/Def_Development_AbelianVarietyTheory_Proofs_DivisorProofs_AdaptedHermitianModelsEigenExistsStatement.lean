-- Prove2me | Definitions.hex_2f.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHermitianModelsEigenExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHermitianModelsEigenExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:15:42.032181+00:00
-- url     : https://prove2.me/theorems/2f1e4b23-6995-5fd7-b1cd-715b0c63f58f
-- title:
--   Adapted Hermitian Models Eigen Exists Statement
-- statement:
--   Definitions and structural lemmas for Adapted Hermitian Models Eigen Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedHermitianModelsEigenExistsStatement.lean

import Mathlib
import Definitions.hex_3e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedHermitianModelsEigenExists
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
open scoped Classical


