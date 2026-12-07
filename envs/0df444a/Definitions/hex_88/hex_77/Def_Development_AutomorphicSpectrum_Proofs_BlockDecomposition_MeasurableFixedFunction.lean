-- Prove2me | Definitions.hex_88.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFixedFunction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFixedFunction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:34:00.035912+00:00
-- url     : https://prove2.me/theorems/8877fe59-b8fd-5cb1-8657-1ad9041f90b8
-- title:
--   Measurable Fixed Function
-- statement:
--   Definitions and structural lemmas for Measurable Fixed Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableFixedFunction.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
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
namespace GlobalTheory.CompanionTheory.GJTwo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def cellU (F : Type) [Field F] : Set ((Fin 2 → F) × F × F) := {p | p.2.2 ≠ 0 ∧ p.1 1 ≠ 0}
def cellG (p : cellU F) : GL (Fin 2) F :=
  uni2 p.1.2.1 * dg2 (Units.mk0 p.1.2.2 p.2.1) 1 * hr p.1.1
end GlobalTheory.CompanionTheory.GJTwo


