-- Prove2me | Definitions.hex_b5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:42.000187+00:00
-- url     : https://prove2.me/theorems/b5854795-3c22-5ff9-8bfc-c2a3267e81bf
-- title:
--   H1 Split Config AIntegral
-- statement:
--   Definitions and structural lemmas for H1 Split Config AIntegral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigAIntegral.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviCompactOpenLiftStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonsplitUnipotentFactorStatement
import Definitions.hex_38.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumInvariantNonsplitPlaceStatement
import Definitions.hex_80.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalThetaEigenStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IndLine.AlphaInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.IndLine.AlphaInert
noncomputable section
namespace GlobalTheory.IndLine.AlphaInert
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.IndLine.AlphaInert


