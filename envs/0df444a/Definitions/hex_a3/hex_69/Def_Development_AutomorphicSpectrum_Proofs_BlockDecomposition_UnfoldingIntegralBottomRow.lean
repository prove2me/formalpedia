-- Prove2me | Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:17.464514+00:00
-- url     : https://prove2.me/theorems/a369cab2-4df5-5040-acae-9806c6ff1f8a
-- title:
--   Unfolding Integral Bottom Row
-- statement:
--   Definitions and structural lemmas for Unfolding Integral Bottom Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnfoldingIntegralBottomRow.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap
namespace GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
def pp (k : Fin 4) (z : ℂ) : ℝ :=
  match k with
  | 0 => max z.re 0
  | 1 => max z.im 0
  | 2 => max (-z.re) 0
  | 3 => max (-z.im) 0
def uu (k : Fin 4) : ℂ := Complex.I ^ (k : ℕ)
section Abstract
variable {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
end Abstract
section Iter
variable {K Z A X : Type*} [MeasurableSpace K] [MeasurableSpace Z] [MeasurableSpace A]
  [MeasurableSpace X] (m₁ : Measure K) (m₂ : Measure Z) (m₃ : Measure A) (m₄ : Measure X)
  [SFinite m₁] [SFinite m₂] [SFinite m₃] [SFinite m₄]
end Iter
section Cont
end Cont
end GlobalTheory.CompanionTheory.RankinUnfold
end


