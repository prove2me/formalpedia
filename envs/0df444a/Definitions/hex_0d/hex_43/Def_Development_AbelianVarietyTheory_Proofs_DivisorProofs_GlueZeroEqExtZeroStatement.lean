-- Prove2me | Definitions.hex_0d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueZeroEqExtZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueZeroEqExtZeroStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T10:47:17.062936+00:00
-- url     : https://prove2.me/theorems/0d4303a0-bf9b-598c-b6ef-28380b5907e6
-- title:
--   Glue Zero Eq Ext Zero Statement
-- statement:
--   Definitions and structural lemmas for Glue Zero Eq Ext Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueZeroEqExtZeroStatement.lean

import Mathlib
import Definitions.hex_fc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueZeroEqExtZero
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo


