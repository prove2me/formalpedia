-- Prove2me | Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:55:17.55389+00:00
-- url     : https://prove2.me/theorems/81ca4570-8ca7-5ff4-9431-8c58748337fe
-- title:
--   Integral Subst
-- statement:
--   Definitions and structural lemmas for Integral Subst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralSubst.lean

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.SphTheta.InertRw
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open Ad3.K.GL2LocalData (nsg rW)
section Nsg
variable {F : Type} [Field F] {E : Type} [Field E] [Algebra F E]
end Nsg
section Local
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] (χ : AddChar F Circle) (σ : E ≃ₐ[F] E)
end Local
end GlobalTheory.CompanionTheory.SphTheta.InertRw
namespace GlobalTheory.CompanionTheory.SphTheta
end GlobalTheory.CompanionTheory.SphTheta


