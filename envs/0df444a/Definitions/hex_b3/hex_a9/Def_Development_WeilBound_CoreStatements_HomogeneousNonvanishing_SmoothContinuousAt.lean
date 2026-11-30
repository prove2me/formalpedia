-- Prove2me | Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:19:52.592419+00:00
-- url     : https://prove2.me/theorems/b3a94c74-51c9-44d8-bac0-e1974051e5a2
-- title:
--   Smooth Continuous At
-- statement:
--   Definitions and structural lemmas for Smooth Continuous At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/SmoothContinuousAt.lean

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
def Loc (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) {n : ℕ} (W : Fin n → Set X) (x : X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (σ : Fin n → Option (Fin e)) (mm : Fin e → ℕ) : Prop :=
  IsCompatChart A ψ ∧ x ∈ ψ.source ∧ ψ.source ⊆ L.U x ∧ (∀ k k' i, σ k = some i → σ k' = some i → k = k') ∧
    (∀ k, W k ∩ ψ.source = {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0}) ∧
    (∀ i, mm i ≠ 0 → ψ x i = 0 ∧ ∃ k, σ k = some i) ∧
    ∃ u : X → ℂ, A.HoloOn ψ.source u ∧ (∀ y ∈ ψ.source, u y ≠ 0) ∧ ∀ y ∈ ψ.source, s x y = u y * ∏ i, ψ y i ^ mm i
variable {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} {n : ℕ} {W : Fin n → Set X}
end PositivityTheory.UnitarySelfGeneration.CSnc


