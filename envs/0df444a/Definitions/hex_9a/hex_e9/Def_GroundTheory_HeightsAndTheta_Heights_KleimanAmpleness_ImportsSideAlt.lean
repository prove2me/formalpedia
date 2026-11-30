-- Prove2me | Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:41:09.154857+00:00
-- url     : https://prove2.me/theorems/9ae92500-d7fe-56b4-a8cf-0bdfda5f2047
-- title:
--   Imports Side Alt
-- statement:
--   Definitions and structural lemmas for Imports Side Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsSideAlt.lean

import Mathlib
import Definitions.hex_f7.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellHOfCellSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
def RowChartAct.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ)
    (e : ι k₀ ≃ Fin (N + 1)) (γ : K → ℤ) (J : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm))
    (I : ∀ k, Finset (ι k)) (r a : Ω),
    r ∈ Kleiman.chartRing S (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J →
    a ∈ cellSec S y γ (baseCell k₀ e J.1 I) → r * a ∈ cellSec S y γ (baseCell k₀ e J.1 I)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


