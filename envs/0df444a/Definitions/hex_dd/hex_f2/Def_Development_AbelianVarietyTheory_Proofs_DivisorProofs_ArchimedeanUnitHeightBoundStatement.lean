-- Prove2me | Definitions.hex_dd.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitHeightBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitHeightBoundStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:08:28.082253+00:00
-- url     : https://prove2.me/theorems/ddf2d549-1850-5bd5-a894-1c5cf24d627b
-- title:
--   Archimedean Unit Height Bound Statement
-- statement:
--   Definitions and structural lemmas for Archimedean Unit Height Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanUnitHeightBoundStatement.lean

import Mathlib
import Definitions.hex_92.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitHeightBound
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix


