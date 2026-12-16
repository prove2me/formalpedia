-- Prove2me | Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Euler
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_Euler
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:54:45.229184+00:00
-- url     : https://prove2.me/theorems/4ad581c6-dd4e-53f0-a891-7dc5cc57fc6e
-- title:
--   Euler
-- statement:
--   Definitions and structural lemmas for Euler, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Euler.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_b0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalFactorDecompositionStatement
import Definitions.hex_d1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProductStatement
import Definitions.hex_44.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationLocalStatement
import Definitions.hex_93.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationKernelStatement
import Definitions.hex_54.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationExtStatement
import Definitions.hex_38.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationIsoCaseAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
namespace GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.ConeEuler


