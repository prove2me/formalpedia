-- Prove2me | Definitions.hex_7f.hex_ff.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_PropFTop
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:48:58.016653+00:00
-- url     : https://prove2.me/theorems/7fff5048-2443-56af-ac16-d87d56b815fd
-- title:
--   Prop FTop
-- statement:
--   Definitions and structural lemmas for Prop FTop, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/PropFTop.lean

import Mathlib
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 GlobalTheory.CompanionTheory.Ar.Top
def PropFTop : Prop :=
  PtsIntegrableStatement → MetricLocalStatement → DegreeStatement →
    ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (T : RootTower Ψ N) (II : IntersectionSystem)
      (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (rd Lval : ℝ),
      IsIntersectionSystem II → T.Conv II → T.Proportional → T.Prop6 II frob → 1 ≤ rd → (∀ p ∈ T.bad, p.Prime) →
      (∀ c τ, ∃ R : RootFlat (T.M 2 c) τ, NearRecord N T.bad rd Lval R.ht) → T.PropF II 4 rd Lval
end GlobalTheory.CompanionTheory.Ar.Flat


