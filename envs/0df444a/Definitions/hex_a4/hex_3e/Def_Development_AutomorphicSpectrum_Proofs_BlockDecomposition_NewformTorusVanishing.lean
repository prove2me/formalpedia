-- Prove2me | Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:05.098504+00:00
-- url     : https://prove2.me/theorems/a43e2451-d807-517f-b1f3-4a2e5299094e
-- title:
--   Newform Torus Vanishing
-- statement:
--   Definitions and structural lemmas for Newform Torus Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.RankinTorusVanishing
open Ad3 Ad3.R
section Mat
variable {R : Type*} [CommRing R]
end Mat
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end Loc
section Main
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {ψ : AddChar F Circle} {ω : Fˣ →* ℂˣ} {lam : ℂ} {W : GL (Fin 2) F → ℂ}
end Main
end GlobalTheory.CompanionTheory.RankinTorusVanishing
end


