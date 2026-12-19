-- Prove2me | Definitions.hex_11.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerLocalFactorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerLocalFactorStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T23:02:45.740398+00:00
-- url     : https://prove2.me/theorems/11c3118a-4c35-5367-9b1a-12d09a774c04
-- title:
--   Doubling Eigen Intertwiner Local Factor Statement
-- statement:
--   Definitions and structural lemmas for Doubling Eigen Intertwiner Local Factor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingEigenIntertwinerLocalFactorStatement.lean

import Mathlib
import Definitions.hex_2a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerLocalFactor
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


