-- Prove2me | Definitions.hex_00.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailMore
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:19:11.245136+00:00
-- url     : https://prove2.me/theorems/00bfd58b-134a-5707-8a8c-bdfafa22dd36
-- title:
--   Imports Tail More
-- statement:
--   Definitions and structural lemmas for Imports Tail More, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsTailMore.lean

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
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
def SegreModel.Statement : Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ω : Type) [Field Ω] (y : (Σ k, ι k) → Ω),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) →
    ∃ (N : ℕ) (e : (∀ k, ι k) ≃ Fin (N + 1)) (x : Fin (N + 1) → Ω),
      (∀ c, x (e c) = ∏ k, y ⟨k, c k⟩) ∧ x ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [Algebra R Ω], IndefiniteRowSideFullHecke.Kleiman2.SameModel R y (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


