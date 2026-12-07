-- Prove2me | Definitions.hex_81.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariable
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:26.886618+00:00
-- url     : https://prove2.me/theorems/814d2ced-c5de-5ba2-ba8f-8373c0fce0c4
-- title:
--   Kernel Functional Equation Of Two Variable
-- statement:
--   Definitions and structural lemmas for Kernel Functional Equation Of Two Variable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFunctionalEquationOfTwoVariable.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_62.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfTrivialInteger
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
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
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.RSKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def mt (r₁ r₃ : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F := !![r₁ 0, r₃ 0; r₁ 1, r₃ 1]
def sw (D : F) : Matrix (Fin 2) (Fin 2) F := !![0, D; -D, 0]
variable [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.RSKernel
end


