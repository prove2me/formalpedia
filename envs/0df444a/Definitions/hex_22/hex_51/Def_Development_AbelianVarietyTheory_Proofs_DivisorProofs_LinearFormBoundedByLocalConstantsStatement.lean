-- Prove2me | Definitions.hex_22.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormBoundedByLocalConstantsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormBoundedByLocalConstantsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:07:58.926023+00:00
-- url     : https://prove2.me/theorems/225121c3-2f73-545a-a08a-aea30688b202
-- title:
--   Linear Form Bounded By Local Constants Statement
-- statement:
--   Definitions and structural lemmas for Linear Form Bounded By Local Constants Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearFormBoundedByLocalConstantsStatement.lean

import Mathlib
import Definitions.hex_00.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormBoundedByLocalConstants
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix


