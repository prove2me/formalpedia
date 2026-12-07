-- Prove2me | Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:55:02.009412+00:00
-- url     : https://prove2.me/theorems/63837c8e-f336-5d04-8077-8f1ca103a92d
-- title:
--   Spherical Split Of Pointwise
-- statement:
--   Definitions and structural lemmas for Spherical Split Of Pointwise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalSplitOfPointwise.lean

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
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
namespace GlobalTheory.CompanionTheory.SphTheta
section Split
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def sphJ (c₁ c₂ : Fˣ →* ℂˣ) (D m : F) (u : Fˣ) : ℂ :=
  intInd (m * u)⁻¹ * intInd (D * u / m) * ((c₁ u : ℂˣ) : ℂ) * (((c₂ u)⁻¹ : ℂˣ) : ℂ)
end Split
end GlobalTheory.CompanionTheory.SphTheta


