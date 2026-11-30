-- Prove2me | Definitions.hex_b2.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoords
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:57:51.542907+00:00
-- url     : https://prove2.me/theorems/b2bdf87c-7bb2-52ea-bdf6-44be5e6855f4
-- title:
--   Snc Model Reindexed Coords
-- statement:
--   Definitions and structural lemmas for Snc Model Reindexed Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncModelReindexedCoords.lean

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_34.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartOfSmoothCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.SncRefine
abbrev bratio {K : Type} {J : K → Type} {Ω : Type} [Field Ω] (y : (Σ k, J k) → Ω) (c : (k : K) → J k) :
    (Σ k, J k) → Ω := fun p => y p / y ⟨p.1, c p.1⟩
abbrev seg {K : Type} [Fintype K] {J : K → Type} {Ω : Type} [Field Ω] (y : (Σ k, J k) → Ω) :
    ((k : K) → J k) → Ω := fun d => ∏ k, y ⟨k, d k⟩
section Ratios
variable {K : Type} [Fintype K] {J : K → Type} {Ω : Type} [Field Ω]
end Ratios
end GlobalTheory.CompanionTheory.Ar.SncRefine


