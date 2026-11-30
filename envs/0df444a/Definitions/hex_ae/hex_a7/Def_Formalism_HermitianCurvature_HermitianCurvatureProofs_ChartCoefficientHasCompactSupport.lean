-- Prove2me | Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:10:45.088057+00:00
-- url     : https://prove2.me/theorems/aea724d0-ff49-5efe-a74f-1ea3bd79eb43
-- title:
--   Chart Coefficient Has Compact Support
-- statement:
--   Definitions and structural lemmas for Chart Coefficient Has Compact Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ChartCoefficientHasCompactSupport.lean

import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.PBI
section mk
variable {k j ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Classical in

def chartCoefficient (b b' : RC k j ρ → ℝ) (Φ : (Fin j → Fin j → ℂ) → Mt k ρ → (Wq →L[ℂ] Wp)) (g : B.Mat k (j + ρ)) :
    Wq →L[ℂ] Wp :=
  if DjU k j ρ g ≠ 0 then
    ((b (chart (Matrix.of.symm g)).1.1 * b' (chart (Matrix.of.symm g)).1.2 : ℝ) : ℂ) •
      Φ (chart (Matrix.of.symm g)).2.1 (chart (Matrix.of.symm g)).2.2
  else 0
def psiC (q : (RC k j ρ × RC k j ρ) × ((Fin j → Fin j → ℂ) × Mt k ρ)) : B.Mat k (j + ρ) :=
  (Rn k j ρ q.1.1)⁻¹ * mMap k j ρ (Matrix.of q.2.1) (Matrix.of q.2.2) * Rn k j ρ q.1.2
end mk
end Formalism.FourierDecayAlt.P.PBI
namespace Formalism.FourierDecayAlt.P.PBI
section cont
open Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
variable {k j ρ : ℕ}
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
end cont
end Formalism.FourierDecayAlt.P.PBI
namespace Formalism.FourierDecayAlt.P.PBI
section cpt
open Formalism.FourierDecayAlt.P.PBI.Sm
variable {k j ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
end cpt
end Formalism.FourierDecayAlt.P.PBI


