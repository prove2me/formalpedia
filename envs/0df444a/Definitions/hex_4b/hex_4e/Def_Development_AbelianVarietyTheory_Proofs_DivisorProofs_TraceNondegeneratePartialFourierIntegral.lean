-- Prove2me | Definitions.hex_4b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceNondegeneratePartialFourierIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceNondegeneratePartialFourierIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:20.341128+00:00
-- url     : https://prove2.me/theorems/4b4e6639-31a1-5275-84b3-85bc9f0d329f
-- title:
--   Trace Nondegenerate Partial Fourier Integral
-- statement:
--   Definitions and structural lemmas for Trace Nondegenerate Partial Fourier Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceNondegeneratePartialFourierIntegral.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_50.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMapIntegrableDistributionStatement
import Definitions.hex_48.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceNondegenerateCoordinateChangeStatement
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
open scoped Classical
noncomputable section
namespace GlobalTheory.SubspaceInt
end GlobalTheory.SubspaceInt
end


