-- Prove2me | Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:08.665998+00:00
-- url     : https://prove2.me/theorems/56f6d184-c625-5b2b-84d6-9746ea130c4a
-- title:
--   Lpart
-- statement:
--   Definitions and structural lemmas for Lpart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Lpart.lean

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
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def mM (ψ : AddChar F Circle) : Measure (Fin 2 × Fin 2 → F) := Measure.pi fun _ => selfDualMeasure ψ
def toM (X : Fin 2 × Fin 2 → F) : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j => X (i, j)
def e1 : Fin 2 → F := ![1, 0]
def col2 (x : Fin 2 → F) : Matrix (Fin 2) (Fin 2) F := !![x 0, 0; x 1, 1]
def Pf (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h z : GL (Fin 2) F) (M : Matrix (Fin 2) (Fin 2) F) : ℂ :=
  Φ (cat3 ((z⁻¹ : GL (Fin 2) F).val * M * (tinv h).val) ((z⁻¹ : GL (Fin 2) F).val *ᵥ e1))
def Lpart (ψ : AddChar F Circle) (p : Matrix (Fin 2) (Fin 2) F → ℂ) : ℂ :=
  ∫ x, p (col2 x) * (ψ (-x 1) : ℂ) ∂LFS.vol2 ψ
def Rpart (ψ : AddChar F Circle) (p : Matrix (Fin 2) (Fin 2) F → ℂ) : ℂ :=
  ∫ X, p (toM X) * (ψ (-(X (0, 1) + X (1, 0))) : ℂ) ∂mM ψ
def rr (ψ : AddChar F Circle) (p : Matrix (Fin 2) (Fin 2) F → ℂ) (c : F) : ℂ :=
  ∫ a, ∫ b, ∫ d, p !![a, b; d, c] * (ψ (-(b + d)) : ℂ) ∂selfDualMeasure ψ ∂selfDualMeasure ψ ∂selfDualMeasure ψ
end D
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair


