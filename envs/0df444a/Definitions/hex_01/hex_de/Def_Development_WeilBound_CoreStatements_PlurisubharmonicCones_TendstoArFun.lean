-- Prove2me | Definitions.hex_01.hex_de.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoArFun
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoArFun
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T23:04:54.798159+00:00
-- url     : https://prove2.me/theorems/01dec674-50fb-514c-92a9-41bff02ea8e9
-- title:
--   Tendsto Ar Fun
-- statement:
--   Definitions and structural lemmas for Tendsto Ar Fun, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoArFun.lean

import Definitions.hex_2a.hex_e4.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushTest
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_55.hex_9f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_GenericFibreIntersectionPullback
import Definitions.hex_43.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionMultilinearAllStatement
import Definitions.hex_a7.hex_22.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MonomialLinesPermutationStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top SheetDecomposition
noncomputable section
namespace LevelTowerAlt.Comparison₂
section Lines
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
end Lines
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
def gapc (c : Ψ × Fin N → ℤ) (r : Ψ × Fin N) : ℤ := (if h : (r.2 : ℕ) + 1 < N then c (r.1, ⟨r.2 + 1, h⟩) else 0) - c r
variable (M : RootModel Ψ N) {II : IntersectionSystem}
end LevelTowerAlt.Comparison₂


