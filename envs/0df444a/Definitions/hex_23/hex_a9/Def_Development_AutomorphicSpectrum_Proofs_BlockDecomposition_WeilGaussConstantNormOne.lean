-- Prove2me | Definitions.hex_23.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOne
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:26:03.847839+00:00
-- url     : https://prove2.me/theorems/23a9c9fc-b363-5ec2-8d9b-262b8d5517e2
-- title:
--   Weil Gauss Constant Norm One
-- statement:
--   Definitions and structural lemmas for Weil Gauss Constant Norm One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantNormOne.lean

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
open Topology Filter
noncomputable section
namespace GlobalTheory.CompanionTheory.GaussLam.Right
section Norm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
end Norm
def kern (E : Type) [Field E] {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra F E] (χ : AddChar F Circle) (g : F → ℂ) (Φ : E → ℂ)
    (p : F × E) : ℂ :=
  g p.1 * nsg E p.1 * (((modulus p.1 : ℝ)⁻¹ : ℝ) : ℂ) *
    ((χ (-(Algebra.norm F p.2) / p.1) : ℂ) * Φ p.2)
section Kernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
end Kernel
end GlobalTheory.CompanionTheory.GaussLam.Right


