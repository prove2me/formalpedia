-- Prove2me | Definitions.hex_1a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBSecondStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBSecondStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T12:46:28.769087+00:00
-- url     : https://prove2.me/theorems/1a2d929d-b0a6-5e6b-8393-a083bbc679d9
-- title:
--   Seesaw Identity Config BSecond Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Identity Config BSecond Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawIdentityConfigBSecondStatement.lean

import Mathlib
import Definitions.hex_13.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawIdentityConfigBSecond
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


