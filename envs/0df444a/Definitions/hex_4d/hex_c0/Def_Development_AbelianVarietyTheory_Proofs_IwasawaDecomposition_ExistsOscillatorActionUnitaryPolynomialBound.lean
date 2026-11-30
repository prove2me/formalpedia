-- Prove2me | Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOscillatorActionUnitaryPolynomialBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:44:20.117415+00:00
-- url     : https://prove2.me/theorems/4dc0d1fb-8a49-5ae5-92ad-4753b0fd6e5a
-- title:
--   Exists Oscillator Action Unitary Polynomial Bound
-- statement:
--   Definitions and structural lemmas for Exists Oscillator Action Unitary Polynomial Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsOscillatorActionUnitaryPolynomialBound.lean

import Mathlib
import Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsQuadOfPlane
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionUnitaryGroupHermitian
import Definitions.hex_c8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOscillatorActionOfGaussianPairings
import Definitions.hex_37.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSmoothOfWeakDerivativeClosedSet
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_ec.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtOscillatorIntegralSymplecticPathStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Matrix GlobalTheory.RealWeil GlobalTheory.Mem.Lift
open scoped RealInnerProductSpace ContDiff Real ComplexOrder Topology
namespace GlobalTheory.Mem.Lift.OscBound
open GlobalTheory.RealWeil.Osc GlobalTheory.RealWeil.UnitaryOsc
section General
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {J : V ≃ₗᵢ[ℝ] V}
  {ρ : V → B →L[ℂ] B} {G : Type} [Group G] {k : G →* (V →L[ℝ] V)} {c : G → ℂ}
end General
section Transport
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
end Transport
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def sand (A A' : Matrix ι ι ℂ) : (ι → ι → ℂ) →L[ℝ] (ι → ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.of.symm (A * Matrix.of M * A')
      map_add' := fun M N => by
        change A * (Matrix.of M + Matrix.of N) * A' = A * Matrix.of M * A' + A * Matrix.of N * A'
        rw [mul_add, add_mul]
      map_smul' := fun r M => by
        change A * (r • Matrix.of M) * A' = r • (A * Matrix.of M * A')
        rw [Matrix.mul_smul, Matrix.smul_mul] }
def kLL (ι : Type) [Fintype ι] : (ι → ι → ℂ) →L[ℝ] (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => kL (Matrix.of M)
      map_add' := fun M N => ContinuousLinearMap.ext fun v => (crd ι).injective (by
        rw [ContinuousLinearMap.add_apply, map_add (crd ι), crd_kL, crd_kL, crd_kL, ← add_mulVec]; rfl)
      map_smul' := fun r M => ContinuousLinearMap.ext fun v => (crd ι).injective (by
        rw [RingHom.id_apply, ContinuousLinearMap.smul_apply, map_smul (crd ι), crd_kL, crd_kL, ← smul_mulVec]; rfl) }
def kM {G : Type} [Group G] (m : G →* Matrix ι ι ℂ) : G →* (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι) where
  toFun g := kL (m g)
  map_one' := by rw [map_one, kL_one]
  map_mul' g g' := by rw [map_mul, kL_mul]
end GlobalTheory.Mem.Lift.OscBound
end


