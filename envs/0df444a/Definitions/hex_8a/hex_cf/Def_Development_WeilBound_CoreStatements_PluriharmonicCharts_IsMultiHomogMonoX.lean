-- Prove2me | Definitions.hex_8a.hex_cf.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMonoX
-- name    : Development_WeilBound_CoreStatements_PluriharmonicCharts_IsMultiHomogMonoX
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T23:00:09.367449+00:00
-- url     : https://prove2.me/theorems/8acfdc4f-107f-5b6b-80f6-194dd8614f5d
-- title:
--   Is Multi Homog Mono X
-- statement:
--   Definitions and structural lemmas for Is Multi Homog Mono X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/IsMultiHomogMonoX.lean

import Mathlib
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Definitions.hex_80.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagDiv
import Definitions.hex_1c.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrd
import Definitions.hex_93.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOrdOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace PositivityTheory.Xgp.W
local instance (priority := 2000) intAlg5 {Φ : Type} [Field Φ] : Algebra ℤ (RatFunc Φ) := Ring.toIntAlgebra _
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
open GroundTheory.Heights₂.Heights.Inter
def monoX (c : ∀ k, ι k) (d : K → ℕ) : MRing ι := ∏ k, X ⟨k, c k⟩ ^ d k
variable {y : (Σ k, ι k) → Φ} {k₀ : K} {B : ι k₀ → Φ} {cf : Φ} {e : K → ℤ}
def totDeg (k₀ : K) (e : K → ℤ) : Option K → ℤ := fun o => o.elim 1 fun k => e k + if k = k₀ then 1 else 0
namespace PenFrame
variable {z : (Σ k, ι k) → L} {c : ∀ k, ι k} (Fr : PenFrame y k₀ B cf e z c)
end PenFrame
end PositivityTheory.Xgp.W


