-- Prove2me | Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:16:45.648956+00:00
-- url     : https://prove2.me/theorems/41e19b9a-934a-58e8-8299-29797bbf31fe
-- title:
--   Gaussian Pairing Integral Cont Diff Ne Zero Diag
-- statement:
--   Definitions and structural lemmas for Gaussian Pairing Integral Cont Diff Ne Zero Diag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GaussianPairingIntegralContDiffNeZeroDiag.lean

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
def evalDiag (x : V) : (V →L[ℝ] V →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.apply ℝ ℂ x).comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℂ) x)
def diagProd (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) (x : V) : ℂ := (ys.map fun y => y x x).prod
def negDef : Set (V →L[ℝ] V →L[ℝ] ℂ) := {B | ∃ ε > 0, ∀ x, (B x x).re ≤ -(ε * ‖x‖ ^ 2)}
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
def gaussMoment (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) (B : V →L[ℝ] V →L[ℝ] ℂ) : ℂ :=
  ∫ x, Complex.exp (B x x) * diagProd ys x ∂μ
def integrandDeriv (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) (B : V →L[ℝ] V →L[ℝ] ℂ) (x : V) :
    (V →L[ℝ] V →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (Complex.exp (B x x) * diagProd ys x) • evalDiag x
omit [MeasurableSpace V] [BorelSpace V] in

def toCont (N : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) : V →L[ℝ] V →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℂ) ≃ₗ[ℝ] (V →L[ℝ] ℂ)).toLinearMap ∘ₗ N)
omit [MeasurableSpace V] [BorelSpace V] in

def pairForm (M : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (p : ℝ × ℝ) : V →L[ℝ] V →L[ℝ] ℂ :=
  toCont (M p.1 + (M p.2).compr₂ (Complex.conjAe.toLinearMap))
end GlobalTheory.GaussPairing


