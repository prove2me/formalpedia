-- Prove2me | Definitions.hex_61.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreLast
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreLast
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:28:03.938427+00:00
-- url     : https://prove2.me/theorems/613099fa-5f6c-5276-8038-e3809dca62ed
-- title:
--   Imports More Last
-- statement:
--   Definitions and structural lemmas for Imports More Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsMoreLast.lean

import Mathlib
import Definitions.hex_cd.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CellMeets
import Definitions.hex_53.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartSecOverOfMem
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver chartRingOver)
def ModelCechRefine.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ)
    (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ → ∀ (γ : K → ℤ)
      (T : Kleiman.SubSystem F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) Ω),
      (∀ J, (T.sub J : Set Ω) = chartSecOver F y k₀ e γ J) →
      ∀ n : ℕ, Nonempty (T.H n ≃ₗ[F] cellH F y γ n)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


