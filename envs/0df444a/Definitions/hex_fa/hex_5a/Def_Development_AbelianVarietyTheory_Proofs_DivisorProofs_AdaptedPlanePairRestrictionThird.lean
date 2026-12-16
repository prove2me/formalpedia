-- Prove2me | Definitions.hex_fa.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionThird
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionThird
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:26:36.670198+00:00
-- url     : https://prove2.me/theorems/fa5acc09-134b-548d-aa65-cad0b4394215
-- title:
--   Adapted Plane Pair Restriction Third
-- statement:
--   Definitions and structural lemmas for Adapted Plane Pair Restriction Third, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairRestrictionThird.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_2f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionAltBis
import Definitions.hex_3e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairVacuumStatement
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivarianceStatement
import Definitions.hex_17.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdelicGLMulVecHaarEqModulusDetStatement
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
namespace GlobalTheory.DblSiegelX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.DblSiegelX


