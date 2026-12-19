-- Prove2me | Definitions.hex_86.hex_38.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_ProdEqNorm
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_ProdEqNorm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T18:51:13.895914+00:00
-- url     : https://prove2.me/theorems/8638a6ee-335d-59e7-a1b9-0adc19d07b4a
-- title:
--   Prod Eq Norm
-- statement:
--   Definitions and structural lemmas for Prod Eq Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/ProdEqNorm.lean

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_fc.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_CountSpanEqZero
import Definitions.hex_2f.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_RelOfComap
import Definitions.hex_42.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_ExistsOfFixed
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLevStatement
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000
section
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end
section
variable {L Γ : Type} [Field L] [Group Γ] (a : Γ → L ≃+* L) (a1 : ∀ f, a 1 f = f)
  (am : ∀ x y f, a (x * y) f = a y (a x f)) {H H' : Subgroup Γ}
  (hn : ∀ γ ∈ H, ∀ δ ∈ H', γ * δ * γ⁻¹ ∈ H') {F F' : Subfield L}
  (hF : ∀ f, f ∈ F ↔ ∀ γ ∈ H, a γ f = f) (hF' : ∀ f, f ∈ F' ↔ ∀ γ ∈ H', a γ f = f)
end


