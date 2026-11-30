-- Prove2me | Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:04:33.727837+00:00
-- url     : https://prove2.me/theorems/69ff0853-5428-4157-b96e-9aad9bb15157
-- title:
--   Torsion Point Padic Abscissa Norm Le One
-- statement:
--   Definitions and structural lemmas for Torsion Point Padic Abscissa Norm Le One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointPadicAbscissaNormLeOne.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
namespace GlobalTheory.TorsionAbscissa
def prodF {K : Type*} [CommRing K] (W : WeierstrassCurve K) (X₁ Z₁ X₂ Z₂ : K) : K :=
  X₁ ^ 2 * X₂ ^ 2 - W.b₄ * X₁ * X₂ * Z₁ * Z₂ - W.b₆ * (X₁ * Z₂ + X₂ * Z₁) * Z₁ * Z₂ -
    W.b₈ * Z₁ ^ 2 * Z₂ ^ 2
def sumF {K : Type*} [CommRing K] (W : WeierstrassCurve K) (X₁ Z₁ X₂ Z₂ : K) : K :=
  2 * X₁ * X₂ * (X₁ * Z₂ + X₂ * Z₁) + W.b₂ * X₁ * X₂ * Z₁ * Z₂ +
    W.b₄ * (X₁ * Z₂ + X₂ * Z₁) * Z₁ * Z₂ + W.b₆ * Z₁ ^ 2 * Z₂ ^ 2
def Rel {K : Type*} [CommRing K] (W : WeierstrassCurve K) (X₁ Z₁ X₂ Z₂ X₃ Z₃ X₄ Z₄ : K) : Prop :=
  (X₃ * Z₄ + X₄ * Z₃) * prodF W X₁ Z₁ X₂ Z₂ = X₃ * X₄ * sumF W X₁ Z₁ X₂ Z₂ ∧
  Z₃ * Z₄ * prodF W X₁ Z₁ X₂ Z₂ = X₃ * X₄ * (X₁ * Z₂ - X₂ * Z₁) ^ 2 ∧
  Z₃ * Z₄ * sumF W X₁ Z₁ X₂ Z₂ = (X₃ * Z₄ + X₄ * Z₃) * (X₁ * Z₂ - X₂ * Z₁) ^ 2
def hX (L : PeriodPair) (z : ℂ) : ℂ := if z ∈ L.lattice then 1 else L.weierstrassP z
def hZ (L : PeriodPair) (z : ℂ) : ℂ := if z ∈ L.lattice then 0 else 1
end GlobalTheory.TorsionAbscissa


