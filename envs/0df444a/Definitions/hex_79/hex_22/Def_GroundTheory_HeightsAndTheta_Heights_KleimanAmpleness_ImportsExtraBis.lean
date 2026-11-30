-- Prove2me | Definitions.hex_79.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraBis
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraBis
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:40:45.984432+00:00
-- url     : https://prove2.me/theorems/79227812-45ba-59de-a3be-db8ab75cacf9
-- title:
--   Imports Extra Bis
-- statement:
--   Definitions and structural lemmas for Imports Extra Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsExtraBis.lean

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
def ModelRowExact.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [LinearOrder K] (ι : K → Type) [∀ k, Fintype (ι k)]
    [∀ k, LinearOrder (ι k)] (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ)
    (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ → ∀ (γ : K → ℤ)
      (J : Kleiman.Chart (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)),
      CellAugExact F y (fun I => cellSec F y γ (baseCell k₀ e J.1 I))
        (Submodule.span F (chartSecOver F y k₀ e γ J))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


