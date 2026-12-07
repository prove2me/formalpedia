-- Prove2me | Definitions.hex_02.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:06.064613+00:00
-- url     : https://prove2.me/theorems/02938472-e2ae-5f39-b366-2aec1b1b2f86
-- title:
--   Rankin Selberg Functional Equation
-- statement:
--   Definitions and structural lemmas for Rankin Selberg Functional Equation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergFunctionalEquation.lean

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
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel ComplexConjugate
namespace GlobalTheory.CompanionTheory.RankinSelberg
section Loc
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
instance sFinite_plane_measure (ψ : AddChar F Circle) : SFinite (m2 ψ) := by unfold m2; infer_instance
end Loc
end GlobalTheory.CompanionTheory.RankinSelberg


