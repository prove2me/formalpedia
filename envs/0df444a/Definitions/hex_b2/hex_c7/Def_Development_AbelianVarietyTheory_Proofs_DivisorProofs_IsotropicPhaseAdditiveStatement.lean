-- Prove2me | Definitions.hex_b2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseAdditiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseAdditiveStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:40:30.753681+00:00
-- url     : https://prove2.me/theorems/b2c7eabb-85eb-52fa-b83a-8bc3efef6bda
-- title:
--   Isotropic Phase Additive Statement
-- statement:
--   Definitions and structural lemmas for Isotropic Phase Additive Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPhaseAdditiveStatement.lean

import Mathlib
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPhaseAdditive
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


