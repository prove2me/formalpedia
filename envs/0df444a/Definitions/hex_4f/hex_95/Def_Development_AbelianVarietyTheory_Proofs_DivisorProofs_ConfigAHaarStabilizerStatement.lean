-- Prove2me | Definitions.hex_4f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:07:25.580701+00:00
-- url     : https://prove2.me/theorems/4f95d67f-92c7-5326-b43d-baf29017ca7d
-- title:
--   Config AHaar Stabilizer Statement
-- statement:
--   Definitions and structural lemmas for Config AHaar Stabilizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarStabilizerStatement.lean

import Mathlib
import Definitions.hex_8e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarStabilizer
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


