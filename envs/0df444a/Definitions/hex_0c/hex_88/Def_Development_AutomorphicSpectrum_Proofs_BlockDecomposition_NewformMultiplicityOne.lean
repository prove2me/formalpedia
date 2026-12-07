-- Prove2me | Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:55.665477+00:00
-- url     : https://prove2.me/theorems/0c88e86d-fe07-58a9-966a-b39433baef40
-- title:
--   Newform Multiplicity One
-- statement:
--   Definitions and structural lemmas for Newform Multiplicity One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformMultiplicityOne.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
open Classical in

def gU (μ : Fˣ →* ℂˣ) (y : F) : ℂ :=
  if h : y ≠ 0 ∧ ord y = 0 then ((μ (Units.mk0 y h.1) : ℂˣ) : ℂ) else 0
def fB (n : ℕ) : F → ℂ := (valBall F (n : ℤ) : Set F).indicator fun _ => (1 : ℂ)
def phi0 (n : ℕ) (μ : Fˣ →* ℂˣ) : (Fin 2 → F) → ℂ := Ad3.SchwartzSpaceL2.pt (fB n) (gU μ)
def Sup (n : ℕ) (r : Fin 2 → F) : Prop := r 0 ∈ valBall F (n : ℤ) ∧ r 1 ≠ 0 ∧ ord (r 1) = 0
variable [MeasurableSpace F] [BorelSpace F]
def Gt (ψ : AddChar F Circle) (μ : Fˣ →* ℂˣ) : F → ℂ := localFourier (selfDualMeasure ψ) ψ (gU μ)
end GlobalTheory.CompanionTheory.RankinTestVector


