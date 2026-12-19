-- Prove2me | Definitions.hex_12.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationLocalIntertwinerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationLocalIntertwinerStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T23:10:54.820663+00:00
-- url     : https://prove2.me/theorems/12a37b5d-623e-534a-b9f7-544357bb0e2d
-- title:
--   Second Configuration Local Intertwiner Statement
-- statement:
--   Definitions and structural lemmas for Second Configuration Local Intertwiner Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationLocalIntertwinerStatement.lean

import Mathlib
import Definitions.hex_54.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationLocalIntertwiner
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


