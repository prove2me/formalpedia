-- Prove2me | Definitions.hex_f0.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OnePt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OnePt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:18:39.807201+00:00
-- url     : https://prove2.me/theorems/f0e3ddcb-1a9b-5d7d-a785-25c465544df1
-- title:
--   One Pt
-- statement:
--   Definitions and structural lemmas for One Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/OnePt.lean

import Mathlib
import Definitions.hex_c4.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PDomination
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
noncomputable def onePt (k : Type) [Field k] : Fin (0 + 1) → RatFunc k := fun _ => 1
def GenericHypGap.Statement : Prop :=
  ∀ (k : Type) [Field k],
    Kleiman.IsDomination k (onePt k) (Kleiman.lineX k) ∧
    (∀ (i : Fin (0 + 1)) (hi : onePt k i ≠ 0), ∀ b ∈ Kleiman.domRing k (onePt k) (Kleiman.lineX k) i,
      ∃ s : k, algebraMap k (RatFunc k) s ≠ 0 ∧
        algebraMap k (RatFunc k) s * b ∈ Kleiman.chartRing k (onePt k) (Kleiman.singleChart hi)) ∧
    ¬ IndefiniteRowSideFullHecke.Kleiman2.SameModel k (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (Kleiman.lineX k)) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (onePt k))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


