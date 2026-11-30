-- Prove2me | Definitions.hex_3b.hex_3f.Def_Development_EtaleCohomology_KummerTheory_PlaceStepPf
-- name    : Development_EtaleCohomology_KummerTheory_PlaceStepPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:30:49.821377+00:00
-- url     : https://prove2.me/theorems/3b3fbd1c-3473-5d2f-a2e0-9f6de0b59978
-- title:
--   Place Step Pf
-- statement:
--   Definitions and structural lemmas for Place Step Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlaceStepPf.lean

import Definitions.hex_16.hex_f6.Def_Development_EtaleCohomology_KummerTheory_PlaceExPf
import Mathlib.RingTheory.Valuation.LocalSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Algebra
namespace LateralTheory.KummerTheory
def PlaceResGood : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (A : LocalSubring K),
  PlaceGood k K A → ∀ (y : K) (S : Subring K) (hAS : A.toSubring ≤ S),
    S = (Algebra.adjoin A.toSubring {y}).toSubring → ∀ (Q : Ideal S) [Q.IsMaximal],
      (maximalIdeal A.toSubring).map (Subring.inclusion hAS) ≤ Q →
        PlaceGood k K (LocalSubring.ofPrime S Q)
end LateralTheory.KummerTheory


