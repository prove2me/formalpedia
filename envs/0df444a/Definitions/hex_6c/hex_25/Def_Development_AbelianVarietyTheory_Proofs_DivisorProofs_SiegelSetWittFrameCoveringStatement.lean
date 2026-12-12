-- Prove2me | Definitions.hex_6c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCoveringStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCoveringStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:33:11.824986+00:00
-- url     : https://prove2.me/theorems/6c253b0d-ac4f-5867-897b-adca149d5f0b
-- title:
--   Siegel Set Witt Frame Covering Statement
-- statement:
--   Definitions and structural lemmas for Siegel Set Witt Frame Covering Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelSetWittFrameCoveringStatement.lean

import Mathlib
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetWittFrameCovering
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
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


