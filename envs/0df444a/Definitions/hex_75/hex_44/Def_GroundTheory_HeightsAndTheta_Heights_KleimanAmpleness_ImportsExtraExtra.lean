-- Prove2me | Definitions.hex_75.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraExtra
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraExtra
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T00:20:57.833281+00:00
-- url     : https://prove2.me/theorems/75445e20-d208-5591-b305-0b87a3efabb5
-- title:
--   Imports Extra Extra
-- statement:
--   Definitions and structural lemmas for Imports Extra Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsExtraExtra.lean

import Mathlib
import Definitions.hex_d4.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_Fintype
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver)
def ModelVeryAmpleEq.Statement : Prop :=
  ∀ (F : Type) [Field F] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra F Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) (N : ℕ) (e : ι k₀ ≃ Fin (N + 1)),
    IndefiniteRowSideFullHecke.Kleiman2.IsModelWithBase F y k₀ → ∀ (β : K → ℤ)
      (Q : Kleiman.LineBundle F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)),
      (∀ c : ℤ, (Q.twist (Kleiman.twistSys F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) c)).secs =
          secOver F y (β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀)) →
      ∀ (a : ℕ) (m : ℤ), 1 ≤ a →
        (Kleiman.IsVeryAmple (Kleiman.twistMul Q.toSubSystem a m) ↔
          IndefiniteRowSideFullHecke.Kleiman2.VeryAmple F y (a • β + m • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


