-- Prove2me | Definitions.hex_01.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxBlock
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxBlock
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T05:59:52.343866+00:00
-- url     : https://prove2.me/theorems/019f4f94-2352-513f-843a-6808f8d14cf9
-- title:
--   Gx Block
-- statement:
--   Definitions and structural lemmas for Gx Block, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/LeviBlockInduction/GxBlock.lean

import Definitions.hex_d2.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxDefs
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Polynomial GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
namespace UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open UpperTheory.V.Z.Gam
def LF (f : ℂ → ℂ) : Prop := ∃ (P : ℂ[X]) (N : ℕ), ∀ x : ℂ, x ≠ 0 → f x = P.eval x / x ^ N
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter


