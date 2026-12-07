-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KirTorus.localFourier_torG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:38.437332+00:00
-- url     : https://prove2.me/submissions/be3f854c-1340-49bc-b121-eebef3e63e7f

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_0a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneSubInvMemIff
import Theorems.hex_28.hex_88.Thm_GroundTheory_LocalField_localFourier_indicator_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KirTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.KirTorus
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) (n : ℕ) (y : F) :
    localFourier (selfDualMeasure ψ) ψ (torG ψ n) y =
      (((selfDualMeasure ψ).real (valBall F (-(n : ℤ)) : Set F) : ℝ) : ℂ) *
        (valBall F (n : ℤ) : Set F).indicator (fun _ => (1 : ℂ)) (1 + y) := by
  obtain ⟨hc, h1, h0⟩ := hψ
  have key := localFourier_indicator_valBall (selfDualMeasure ψ) hc h1 (-(n : ℤ)) (1 + y)
  rw [h0, zero_sub, neg_neg] at key
  rw [← key]
  unfold localFourier
  congr 1
  funext x
  by_cases hx : x ∈ (valBall F (-(n : ℤ)) : Set F)
  · rw [torG, Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_add, mul_one,
      AddChar.map_add_eq_mul, Circle.coe_mul, one_mul]
  · rw [torG, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, zero_mul]
end GlobalTheory.CompanionTheory.KirTorus
