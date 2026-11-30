-- Prove2me | Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T10:27:00.917964+00:00
-- url     : https://prove2.me/theorems/fbac43c8-e720-5366-a07e-fc822c302ede
-- title:
--   Sphere Mean Eq Mahler
-- statement:
--   Definitions and structural lemmas for Sphere Mean Eq Mahler, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SphereMeanEqMahler.lean

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise
section Cone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
open Classical in

def radial (p : sphere (0 : E) 1) (z : E) : sphere (0 : E) 1 :=
  ⟨if z = 0 then (p : E) else ‖z‖⁻¹ • z, by
    split_ifs with h
    · exact p.2
    · simp [norm_smul, h]⟩
def ballP (μ : Measure E) : Measure E := (μ (ball 0 1))⁻¹ • μ.restrict (ball 0 1)
instance (μ : Measure E) [μ.IsAddHaarMeasure] : IsProbabilityMeasure (ballP μ) := by
  constructor
  have h0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have h1 : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  simp [ballP, ENNReal.inv_mul_cancel h0 h1]
end Cone
section Avg
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
end Avg
section Lin
variable {N k : ℕ}
def phi (B C : Matrix (Fin N) (Fin N) ℂ) (h1 : C * B = 1) (h2 : B * C = 1) :
    (Fin k → EuclideanSpace ℂ (Fin N)) ≃ₗ[ℂ] (Fin k × Fin N → ℂ) where
  toFun z p := (B *ᵥ fun a => z p.1 a) p.2
  invFun u i := WithLp.toLp 2 (C *ᵥ fun a => u (i, a))
  map_add' x y := by
    ext p
    exact congrFun (mulVec_add B _ _) p.2
  map_smul' c x := by
    ext p
    exact congrFun (mulVec_smul B c _) p.2
  left_inv z := by
    ext i a
    simp [mulVec_mulVec, h1]
  right_inv u := by
    ext p
    simp [mulVec_mulVec, h2]
end Lin
end GlobalTheory.CompanionTheory.Ar.HS.SphereMean


