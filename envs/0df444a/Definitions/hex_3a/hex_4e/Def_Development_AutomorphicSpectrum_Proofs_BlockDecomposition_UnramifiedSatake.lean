-- Prove2me | Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:42.155083+00:00
-- url     : https://prove2.me/theorems/3a4e8fcb-e211-505f-9262-6ca55667a805
-- title:
--   Unramified Satake
-- statement:
--   Definitions and structural lemmas for Unramified Satake, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedSatake.lean

import Mathlib
import Definitions.hex_1c.hex_f8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_AdmInv
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_1c.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_Pack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
noncomputable section
namespace GlobalTheory.CompanionTheory.UnramifiedGammaFactor
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def Un (μ : Fˣ →* ℂˣ) : Prop := ∀ x, ‖((μ x : ℂˣ) : ℂ)‖ = 1
end Loc
section Loc3
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
end Loc3
section Glob
open scoped Classical
variable {K : Type} [Field K] [NumberField K]
def PT (DK : DatK K) (c : HeckeCharacter K) (T : Finset (PlK K)) (s : ℂ) : ℂ :=
  ∏ w ∈ T, lf3 (DK.ν w) (localChar c w) s
end Glob
section Main
open scoped Classical
end Main
end GlobalTheory.CompanionTheory.UnramifiedGammaFactor


