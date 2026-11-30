-- Prove2me | Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:32:34.398954+00:00
-- url     : https://prove2.me/theorems/6afbb7cf-1f37-4116-afbe-5164d158273b
-- title:
--   Imports Ter Extra
-- statement:
--   Definitions and structural lemmas for Imports Ter Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTerExtra.lean

import Mathlib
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver)
def ChartSecGen.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase S y k₀ → ∀ (β : K → ℤ) (n : ℕ) (η : Fin n → Ω),
      (∀ j, η j ∈ secOver S y β) →
      (GeneratesOver S y β η ↔
        ∀ I : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm),
          (Submodule.span (Kleiman.chartRing S (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) I) (Set.range η) : Set Ω) =
            chartSecOver S y k₀ e β I)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


