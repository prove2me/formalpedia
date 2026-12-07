-- Prove2me | Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:18.795522+00:00
-- url     : https://prove2.me/theorems/60107dac-1461-515d-b923-737e2431921e
-- title:
--   Th
-- statement:
--   Definitions and structural lemmas for Th, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Th.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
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
namespace GlobalTheory.CompanionTheory.DampedZetaMajorant
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def wR (p : Fˣ × Fˣ × GL (Fin 2) F) : ℝ := (modulus (p.1 : F) : ℝ)⁻¹
def Jm (φ₀ φ : (Fin 2 → F) → ℂ) (V : GL (Fin 2) F → ℂ) (ν' : Fˣ →* ℂˣ) (s : ℂ)
    (p : GL (Fin 2) F × Fˣ) : ℂ :=
  φ₀ (e1r p.1) * φ (e2r p.1) * (((ν' (GeneralLinearGroup.det p.1))⁻¹ : ℂˣ) : ℂ) *
    mp (GeneralLinearGroup.det p.1) (s + 1 / 2) *
    (V (dg2 p.2 1 * p.1) * ((ν' p.2 : ℂˣ) : ℂ) * mp p.2 (s - 1 / 2))
def Th (q : Fˣ × GL (Fin 2) F) : GL (Fin 2) F × Fˣ := (dg2 q.1 1 * q.2, q.1⁻¹)
end D
end GlobalTheory.CompanionTheory.DampedZetaMajorant


