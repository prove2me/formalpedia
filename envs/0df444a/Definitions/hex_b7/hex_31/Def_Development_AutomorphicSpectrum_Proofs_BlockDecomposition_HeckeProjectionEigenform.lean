-- Prove2me | Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:24.563299+00:00
-- url     : https://prove2.me/theorems/b731006d-c72f-5e35-89ad-80e798098f03
-- title:
--   Hecke Projection Eigenform
-- statement:
--   Definitions and structural lemmas for Hecke Projection Eigenform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
def Fn (φ : G2 → ℂ) (c : HeckeCharacter ℚ) (u u' g : G2) : ℂ := φ (g * u) * conj (φ (g * u')) * cdet c g
def Pr (μ : Measure G2) (𝓕 : Set G2) (φ : G2 → ℂ) (c : HeckeCharacter ℚ) (u u' : G2) : ℂ :=
  ∫ g in 𝓕 ∩ band, Fn φ c u u' g ∂μ
section Pair
variable {φ : G2 → ℂ} {ω c : HeckeCharacter ℚ}
variable {μ : Measure G2} {𝓕 : Set G2}
end Pair
section Local
end Local
section Key
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Key
end GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
end


