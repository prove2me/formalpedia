-- Prove2me | Definitions.hex_60.hex_88.Def_Development_WeilBound_CoreStatements_FlagImmersions_IpZeroRight
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_IpZeroRight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:05:24.214363+00:00
-- url     : https://prove2.me/theorems/608811e9-75dc-50bc-8872-6ca9b05da3b0
-- title:
--   Ip Zero Right
-- statement:
--   Definitions and structural lemmas for Ip Zero Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/IpZeroRight.lean

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_f9.hex_e6.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifRiem
import Definitions.hex_4f.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianRestrictionOrthonormalCoordsStatement
import Definitions.hex_65.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenusEqCardMulSignatureStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
namespace RootFieldNumerics.PC
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
section Cx
variable (b : Module.Basis (Fin (2 * g)) ℤ Λ)
def Pc (R : RiemLat E g Λ) : (Fin (2 * g) → ℂ) →ₗ[ℂ] (Fin g → ℂ) := Fintype.linearCombination ℂ fun k => R.P (b k)
def io (a : Λ) : Fin (2 * g) → ℂ := fun k => (b.repr a k : ℂ)
def act (a : 𝓞 E) (ξ : Fin (2 * g) → ℂ) : Fin (2 * g) → ℂ := ∑ k, ξ k • io b (a • b k)
end Cx
end RootFieldNumerics.PC


