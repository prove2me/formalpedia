-- Prove2me | Definitions.hex_6b.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMeasureMapScalingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMeasureMapScalingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:15:02.259553+00:00
-- url     : https://prove2.me/theorems/6b8956db-bba9-501f-a8b7-098dadbd957f
-- title:
--   Pi Measure Map Scaling Statement
-- statement:
--   Definitions and structural lemmas for Pi Measure Map Scaling Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PiMeasureMapScalingStatement.lean

import Mathlib
import Definitions.hex_82.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PiMeasureMapScaling
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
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


