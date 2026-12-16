-- Prove2me | Definitions.hex_a7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBFirstStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBFirstStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:26:47.204965+00:00
-- url     : https://prove2.me/theorems/a73ba61f-f522-5270-aed6-ea1f980692d9
-- title:
--   Seesaw Identity Config BFirst Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Identity Config BFirst Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigBFirstStatement.lean

import Mathlib
import Definitions.hex_a3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBFirst
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)


