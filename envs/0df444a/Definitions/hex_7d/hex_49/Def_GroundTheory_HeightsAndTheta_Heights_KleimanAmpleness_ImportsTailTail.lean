-- Prove2me | Definitions.hex_7d.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTail
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:41:58.736608+00:00
-- url     : https://prove2.me/theorems/7d494cd9-cb1f-5b97-a1d0-06a04b5bd19a
-- title:
--   Imports Tail Tail
-- statement:
--   Definitions and structural lemmas for Imports Tail Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTailTail.lean

import Mathlib
import Definitions.hex_72.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisExtra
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
def SpanSecs.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1))
    (x : Fin (N + 1) → Ω), x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm → IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ →
      ∀ (T : Set Ω) (d : ℤ) (s : Ω),
        s ∈ (⨅ I : Kleiman.Chart x,
            (Submodule.span (Kleiman.chartRing F x I) T * Kleiman.twistMod F x d I).restrictScalars F) ↔
          ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) →
            s * y ⟨k₀, c k₀⟩ ^ (-d) ∈ Submodule.span (chartRingOver F y c) T
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


