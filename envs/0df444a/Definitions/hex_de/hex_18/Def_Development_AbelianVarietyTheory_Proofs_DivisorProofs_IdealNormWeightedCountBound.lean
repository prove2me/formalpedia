-- Prove2me | Definitions.hex_de.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormWeightedCountBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormWeightedCountBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:52.077796+00:00
-- url     : https://prove2.me/theorems/de1810ca-59e8-579d-953c-40a1a0e124cb
-- title:
--   Ideal Norm Weighted Count Bound
-- statement:
--   Definitions and structural lemmas for Ideal Norm Weighted Count Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormWeightedCountBound.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIntersectionNormSeriesBoundStatement
import Definitions.hex_d7.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubidealNormPowerSeriesBoundStatement
import Definitions.hex_7c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormIdealElementsFiniteCountStatement
import Definitions.hex_70.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePointWeightedPowerSumBoundStatement
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IdealBoxSum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
abbrev normW (w : InfinitePlace F) (c : E) : ℝ :=
  ‖Algebra.norm w.Completion (inclR (F := F) w.Completion c)‖
end GlobalTheory.IdealBoxSum
namespace GlobalTheory.IdealBoxSum
end GlobalTheory.IdealBoxSum


