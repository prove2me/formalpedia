-- Prove2me | Definitions.hex_6b.hex_0d.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentPhaseNontrivial
-- name    : Development_AutomorphicArithmetic_DivisorFrames_UnipotentPhaseNontrivial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:32.494478+00:00
-- url     : https://prove2.me/theorems/6b0d0306-cba1-5b7b-b2fa-7eddc0c157b1
-- title:
--   Unipotent Phase Nontrivial
-- statement:
--   Definitions and structural lemmas for Unipotent Phase Nontrivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentPhaseNontrivial.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_cc.hex_08.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsUnipotentHeisenberg
import Definitions.hex_8c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharExistsNeOneStatement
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
open GlobalTheory.ConeSmallUnf
noncomputable section
namespace UpperTheory.HermPhaseNe
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end UpperTheory.HermPhaseNe
end


