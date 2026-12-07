-- Prove2me | Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:49.056244+00:00
-- url     : https://prove2.me/theorems/ee477a03-d7c5-5f50-8d17-a7a02f760ed6
-- title:
--   Aq
-- statement:
--   Definitions and structural lemmas for Aq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Aq.lean

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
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
namespace GlobalTheory.CompanionTheory.GL2Unfolding
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def Bq (ψ : AddChar F Circle) (W₀ W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (s : ℂ)
    (g h : GL (Fin 2) F) : ℂ :=
  W₀ h * W' (h * g) * pFT ψ Φ g.val (e2r h) * mp (GeneralLinearGroup.det h) s
def Aq (ψ : AddChar F Circle) (W₀ W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (s : ℂ)
    (q : (Fˣ × Fˣ × GL (Fin 2) F) × GL (Fin 2) F) : ℂ :=
  mp (GeneralLinearGroup.det q.2) (s + 1 / 2) *
    (((GlobalTheory.CompanionTheory.DampedZetaMajorant.wR q.1 : ℝ) : ℂ) * Bq ψ W₀ W' Φ s q.2 (hI q.1 * q.2⁻¹))
open Classical in

def Mj (R B σ ε : ℝ) (g : GL (Fin 2) F) (p : Fˣ × Fˣ × GL (Fin 2) F) : ℝ :=
  if (∀ i j, (modulus (g.val i j) : ℝ) ≤ R) ∧ (modulus (p.2.1 : F) : ℝ) ≤ R ∧ (modulus (p.1 : F) : ℝ) ≤ B then
    (modulus (p.1 : F) : ℝ) ^ (σ + 1 - 2 * ε) * (modulus (p.2.1 : F) : ℝ) ^ (2 * σ) *
      ((modulus (g.val).det : ℝ) / GlobalTheory.CompanionTheory.GJTwo.mx (e2r (p.2.2 * g)) ^ 2) ^ (1 / 2 - ε)
  else 0
end D
end GlobalTheory.CompanionTheory.GL2Unfolding


