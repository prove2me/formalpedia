-- Prove2me | Definitions.hex_b4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerHaarAdelic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerHaarAdelic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:22.607299+00:00
-- url     : https://prove2.me/theorems/b440ef07-4d62-5c34-8484-41d6c0d50c4d
-- title:
--   Config BStabilizer Haar Adelic
-- statement:
--   Definitions and structural lemmas for Config BStabilizer Haar Adelic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerHaarAdelic.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpanFunctionInterpolationBasisStatement
import Definitions.hex_02.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarUnfoldingStatement
import Definitions.hex_0b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLevelMeasureStatement
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarLocalFactorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
namespace GlobalTheory.ConeDecompWeil
end GlobalTheory.ConeDecompWeil
end


