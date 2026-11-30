-- Prove2me | Definitions.hex_dd.hex_dd.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeTateCokerSharp
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeTateCokerSharp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:06:05.768392+00:00
-- url     : https://prove2.me/theorems/dddd9f4b-a2a1-5f92-9e44-474f93e6e3e3
-- title:
--   Hodge Tate Coker Sharp
-- statement:
--   Definitions and structural lemmas for Hodge Tate Coker Sharp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/HodgeTateCokerSharp.lean

import Mathlib
import Definitions.hex_89.hex_ab.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__FarguesHodgeTate_f90cb4c2f3d1a659
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.HT
open TensorProduct GlobalTheory.PDivGroup
def HodgeTateCokerSharp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal)
    (O : Type) [CommRing O] [Algebra O C] [Algebra ℤ_[p] O], v.Integers O → v (p : C) < 1 →
    IsAdicComplete (Ideal.span {(p : O)}) O → ∀ G : PDivGroup p O,
    ∀ κ : O, v (algebraMap O C κ) ^ (p - 1) ≤ v (p : C) →
      ∀ w : G.dual.omega, κ • w ∈ LinearMap.range (hodgeTateLinear G)
end GlobalTheory.CompanionTheory.Ar.HT


