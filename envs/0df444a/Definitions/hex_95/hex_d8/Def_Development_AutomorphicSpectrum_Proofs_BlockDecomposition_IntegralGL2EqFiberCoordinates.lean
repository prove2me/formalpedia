-- Prove2me | Definitions.hex_95.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralGL2EqFiberCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:53:14.019381+00:00
-- url     : https://prove2.me/theorems/95d89b2c-1c60-57d0-a8e2-1470c7864c6c
-- title:
--   Integral GL2 Eq Fiber Coordinates
-- statement:
--   Definitions and structural lemmas for Integral GL2 Eq Fiber Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralGL2EqFiberCoordinates.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_88.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFixedFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.GJTwo
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
open Classical in

def cellPsi (p : (Fin 2 → F) × F × F) : GL (Fin 2) F :=
  if h : p ∈ cellU F then cellG ⟨p, h⟩ else 1
def cellD (p : (Fin 2 → F) × F × F) : ℝ≥0 := ((modulus p.2.2 : ℝ) ^ (-2 : ℤ)).toNNReal
def cellNu (ψ : AddChar F Circle) : Measure ((Fin 2 → F) × F × F) :=
  ((cM ψ).restrict (cellU F)).withDensity fun p => (cellD p : ℝ≥0∞)
end GlobalTheory.CompanionTheory.GJTwo


