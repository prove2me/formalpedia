-- Prove2me | Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:20:52.377982+00:00
-- url     : https://prove2.me/theorems/16adc09d-1055-5025-b05b-4643ffaaa13a
-- title:
--   Integrable Bounded Mul Weight Five
-- statement:
--   Definitions and structural lemmas for Integrable Bounded Mul Weight Five, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableBoundedMulWeightFive.lean

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
noncomputable section
namespace GlobalTheory.CompanionTheory.ParsC
abbrev V2 : Type := Fin 2 → ℂ
def mv (κ : M22) (z : V2) : V2 := (Matrix.of κ).mulVec z
def col (κ : M22) (y : V2) : M23 := ![![κ 0 0, κ 0 1, y 0], ![κ 1 0, κ 1 1, y 1]]
def ip (κ : M22) : ℂ := κ 0 0 * (starRingEnd ℂ) (κ 0 1) + κ 1 0 * (starRingEnd ℂ) (κ 1 1)
def nr (κ : M22) : ℝ := ‖κ 0 1‖ ^ 2 + ‖κ 1 1‖ ^ 2
def D0 (κ : M22) : ℝ := (max (‖(Matrix.of κ).det‖ ^ 2) (‖ip κ‖ ^ 2 / nr κ))⁻¹
def w5 (y : V2) : ℝ := ((1 + ‖y‖) ^ 5)⁻¹
def gw (ε : ℝ) (v w : ℂ) : ℝ := Ad3.K.LC.C.ge ε (w - v)
def G1 (ε : ℝ) (v c w : ℂ) : ℝ := -2 * Real.pi * ε ^ 2 * (((starRingEnd ℂ) c * (w - v)).re) * gw ε v w
def G2 (ε : ℝ) (v c w : ℂ) : ℝ :=
  (-2 * Real.pi * ε ^ 2 * ‖c‖ ^ 2 + 4 * Real.pi ^ 2 * ε ^ 4 * (((starRingEnd ℂ) c * (w - v)).re) ^ 2) * gw ε v w
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
def dq (Ψ : SchwartzMap (M23 × V2) F) : SchwartzMap (M23 × V2) (V2 →L[ℝ] F) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ)
    ((ContinuousLinearMap.compL ℝ V2 (M23 × V2) F).flip (ContinuousLinearMap.inr ℝ M23 V2))
    (SchwartzMap.fderivCLM ℝ (M23 × V2) F Ψ)
def AF (Ψ : SchwartzMap (M23 × V2) F) (ε : ℝ) (κ : M22) (v : ℂ) (q : V2) : F :=
  ∫ z : V2, (psiC (-(z 1)) * (gw ε v (z 0) : ℂ)) • Ψ (col κ (mv κ z), q)
end
end GlobalTheory.CompanionTheory.ParsC


