-- Prove2me | Definitions.hex_74.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeEqAmpJAndBesselEqDoubleIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T04:50:53.324454+00:00
-- url     : https://prove2.me/theorems/74d5e77d-5907-5767-97c9-a0be65ab9620
-- title:
--   Amplitude Eq Amp JAnd Bessel Eq Double Integral
-- statement:
--   Definitions and structural lemmas for Amplitude Eq Amp JAnd Bessel Eq Double Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeEqAmpJAndBesselEqDoubleIntegral.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
end GlobalTheory.SgInf.AmpJ
noncomputable section
namespace GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
def lmulEquiv (γ : Mat k r) (hγ : IsUnit γ.det) : Mt k r ≃ᵐ Mt k r :=
  Homeomorph.toMeasurableEquiv
    { toFun := lmulM γ
      invFun := lmulM γ⁻¹
      left_inv := fun x => by
        show γ⁻¹ * (γ * Matrix.of x) = Matrix.of x
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hγ, Matrix.one_mul]
      right_inv := fun x => by
        show γ * (γ⁻¹ * Matrix.of x) = Matrix.of x
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hγ, Matrix.one_mul]
      continuous_toFun := (continuous_const (y := γ)).matrix_mul (continuous_id (X := Mat k r))
      continuous_invFun := (continuous_const (y := γ⁻¹)).matrix_mul (continuous_id (X := Mat k r)) }
end GlobalTheory.SgInf.AmpJ
noncomputable section
namespace GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
end GlobalTheory.SgInf.AmpJ
noncomputable section
namespace GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
def mulP (p : Mt k r × Mt k r) : Mt k r := lmulM (Matrix.of p.1) p.2
def splitS (s : Mt k r) : Mt k r × Mt k r :=
  (hPart k r (Matrix.of s), mulP (invM (hPart k r (Matrix.of s)), s))
end GlobalTheory.SgInf.AmpJ
noncomputable section
namespace GlobalTheory.SgInf.AmpJ
variable {k r : ℕ}
def inv4 (p : (Mt k r × Mt k r) × (Mt k r × Mt k r)) : (Mt k r × Mt k r) × (Mt k r × Mt k r) :=
  Prod.map (Prod.map invM invM) (Prod.map invM invM) p
end GlobalTheory.SgInf.AmpJ
namespace GlobalTheory.SgInf.AmpJ
end GlobalTheory.SgInf.AmpJ


