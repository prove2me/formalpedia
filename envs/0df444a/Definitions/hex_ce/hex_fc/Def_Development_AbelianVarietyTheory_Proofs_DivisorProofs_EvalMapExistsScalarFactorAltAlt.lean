-- Prove2me | Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapExistsScalarFactorAltAlt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapExistsScalarFactorAltAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:40:57.832496+00:00
-- url     : https://prove2.me/theorems/cefce0ef-c2b6-542d-a886-c2b9d31d79ea
-- title:
--   Eval Map Exists Scalar Factor Alt Alt
-- statement:
--   Definitions and structural lemmas for Eval Map Exists Scalar Factor Alt Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalMapExistsScalarFactorAltAlt.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_89.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSchwartzSetIntegralShiftStatement
import Definitions.hex_2b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAdaptedPlaneEigenMapStatement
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
noncomputable section
namespace GlobalTheory.XiTermDecay
end GlobalTheory.XiTermDecay


