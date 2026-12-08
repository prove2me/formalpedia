-- Prove2me | Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedModelCompatibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedModelCompatibleStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T17:30:24.766739+00:00
-- url     : https://prove2.me/theorems/4553dbe4-bc58-59d2-8069-5e41c8371fe0
-- title:
--   Double Adapted Model Compatible Statement
-- statement:
--   Definitions and structural lemmas for Double Adapted Model Compatible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubleAdaptedModelCompatibleStatement.lean

import Mathlib
import Definitions.hex_66.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleAdaptedModelCompatible
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelG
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


