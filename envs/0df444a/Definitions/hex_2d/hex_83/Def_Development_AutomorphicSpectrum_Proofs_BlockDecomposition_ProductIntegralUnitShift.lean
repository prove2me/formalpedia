-- Prove2me | Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:40:12.042979+00:00
-- url     : https://prove2.me/theorems/2d830dd3-e99a-5f8c-a5a5-96373c5a65cf
-- title:
--   Product Integral Unit Shift
-- statement:
--   Definitions and structural lemmas for Product Integral Unit Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIntegralUnitShift.lean

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
namespace GlobalTheory.CompanionTheory.FexTheta.ProdSum
open GlobalTheory.CompanionTheory.ThetaUnits
open Classical in

def gL (Sv : Finset Pl) (f : ∀ v : Pl, (Qv v)ˣ → ℂ) (v : Pl) (k : ℤ) : ℂ :=
  if v ∈ Sv then ∫ u in unQ v, f v (unifUnit (Qv v) ^ k * u) ∂multHaar (Qv v)
  else f v (unifUnit (Qv v) ^ k)
end GlobalTheory.CompanionTheory.FexTheta.ProdSum


