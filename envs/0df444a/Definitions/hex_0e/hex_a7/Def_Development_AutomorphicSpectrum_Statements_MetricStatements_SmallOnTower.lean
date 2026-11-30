-- Prove2me | Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
-- name    : Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:48:26.630589+00:00
-- url     : https://prove2.me/theorems/0ea70c3e-fb76-52c5-abf7-9c8b46063aa6
-- title:
--   Small On Tower
-- statement:
--   Definitions and structural lemmas for Small On Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/MetricStatements/SmallOnTower.lean

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Small
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top Filter Topology
def SmallOnTower : Prop :=
  VolumeInputs →
  ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (II : IntersectionSystem) (B : ℕ)
    (u : Wt Ψ N) (g Λ cs cc ρ : ℝ) (G : ∀ c, GenModel (T.M B c) Λ),
    IsFullIntersectionSystem II → 1 ≤ dimFl Ψ N → T.T1 II → WeightHyp T.j u g → bigB0 u g < B + 1 →
    Real.log Λ ≤ cs → 0 ≤ cc → (∀ c, (1 - ρ) * (G c).del ≤ T.vol c * flagDeg u) →
    (∀ c, (G c).HasInputs (T.lamS u) cc) →
    ((∀ c, 0 ≤ (G c).ht II + cs) ∧ 0 ≤ cc ∧
      ∀ c, (1 - ρ) * max 0 (T.slope II B c u + cs) ≤ (G c).ht II + cs + cc) ∧
    ∀ c, T.vol c * flagDeg u ≤ (G c).del
end GlobalTheory.CompanionTheory.Ar.Small


