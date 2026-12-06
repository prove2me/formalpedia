-- Prove2me | Definitions.hex_c5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelHaarIntegrableBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelHaarIntegrableBasisStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:11:17.523364+00:00
-- url     : https://prove2.me/theorems/c57df31b-d31f-531f-8403-f916343cb231
-- title:
--   Siegel Haar Integrable Basis Statement
-- statement:
--   Definitions and structural lemmas for Siegel Haar Integrable Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelHaarIntegrableBasisStatement.lean

import Mathlib
import Definitions.hex_90.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelHaarIntegrableBasis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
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


