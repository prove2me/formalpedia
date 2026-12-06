-- Prove2me | Definitions.hex_21.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVectorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVectorStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T23:03:27.213115+00:00
-- url     : https://prove2.me/theorems/218f2b14-56a5-5339-be10-f8bf36e24954
-- title:
--   Exists Unitary Scaling Vector Statement
-- statement:
--   Definitions and structural lemmas for Exists Unitary Scaling Vector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitaryScalingVectorStatement.lean

import Mathlib
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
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


