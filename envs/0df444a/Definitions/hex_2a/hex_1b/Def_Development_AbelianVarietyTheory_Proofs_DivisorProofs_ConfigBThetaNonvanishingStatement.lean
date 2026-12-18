-- Prove2me | Definitions.hex_2a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaNonvanishingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaNonvanishingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:00:06.989011+00:00
-- url     : https://prove2.me/theorems/2a1b91cd-877c-561a-8edd-0a81385c4849
-- title:
--   Config BTheta Nonvanishing Statement
-- statement:
--   Definitions and structural lemmas for Config BTheta Nonvanishing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaNonvanishingStatement.lean

import Mathlib
import Definitions.hex_06.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaNonvanishing
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)


