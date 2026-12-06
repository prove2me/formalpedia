-- Prove2me | Definitions.hex_08.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseInverseFormulaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseInverseFormulaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:39:38.82352+00:00
-- url     : https://prove2.me/theorems/08bf8f71-c3bc-579c-a85f-f2989f3549f7
-- title:
--   Isotropic Phase Inverse Formula Statement
-- statement:
--   Definitions and structural lemmas for Isotropic Phase Inverse Formula Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseInverseFormulaStatement.lean

import Mathlib
import Definitions.hex_78.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseInverseFormula
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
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


