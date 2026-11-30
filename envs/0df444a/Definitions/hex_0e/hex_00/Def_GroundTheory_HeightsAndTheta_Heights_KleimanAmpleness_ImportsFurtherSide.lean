-- Prove2me | Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:27:32.951481+00:00
-- url     : https://prove2.me/theorems/0e00800e-b662-471c-a539-8097d216cc22
-- title:
--   Imports Further Side
-- statement:
--   Definitions and structural lemmas for Imports Further Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsFurtherSide.lean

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
def ModelInvariants.Statement : Prop :=
  ∀ (S : Type) [CommRing S] (Ω : Type) [Field Ω] [Algebra S Ω] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)]
    (y : (Σ k, ι k) → Ω) (y' : (Σ k, ι' k) → Ω),
    (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → (∀ k, ∃ i, y' ⟨k, i⟩ ≠ 0) → IndefiniteRowSideFullHecke.Kleiman2.SameModel S y y' →
    (IndefiniteRowSideFullHecke.Kleiman2.IsBirational S y ↔ IndefiniteRowSideFullHecke.Kleiman2.IsBirational S y') ∧
      (IndefiniteRowSideFullHecke.Kleiman2.IsNormalModel S y ↔ IndefiniteRowSideFullHecke.Kleiman2.IsNormalModel S y')
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


