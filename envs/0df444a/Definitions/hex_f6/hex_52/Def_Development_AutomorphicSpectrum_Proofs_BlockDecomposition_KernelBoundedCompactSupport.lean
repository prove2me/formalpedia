-- Prove2me | Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:37.487332+00:00
-- url     : https://prove2.me/theorems/f6521afe-8f4d-54f6-9a68-979e36c1bfad
-- title:
--   Kernel Bounded Compact Support
-- statement:
--   Definitions and structural lemmas for Kernel Bounded Compact Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelBoundedCompactSupport.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.GJTwo.PhkS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
instance instLeft (ψ : AddChar F Circle) : (LFS.vol2 ψ).IsAddLeftInvariant := by
  unfold LFS.vol2
  infer_instance
instance instCompacts (ψ : AddChar F Circle) : IsFiniteMeasureOnCompacts (LFS.vol2 ψ) := by
  unfold LFS.vol2
  infer_instance
end GlobalTheory.CompanionTheory.GJTwo.PhkS


