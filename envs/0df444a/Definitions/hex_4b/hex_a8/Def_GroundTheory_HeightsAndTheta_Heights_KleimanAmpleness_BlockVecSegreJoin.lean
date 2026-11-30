-- Prove2me | Definitions.hex_4b.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockVecSegreJoin
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_BlockVecSegreJoin
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:18:49.570659+00:00
-- url     : https://prove2.me/theorems/4ba84c51-0f59-52ab-afd2-f53eedc27cda
-- title:
--   Block Vec Segre Join
-- statement:
--   Definitions and structural lemmas for Block Vec Segre Join, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/BlockVecSegreJoin.lean

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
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
instance segreIdx.fintype {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] :
    ∀ k, Fintype (Sum.elim (fun _ : Unit => ∀ k, ι k) ι k) := fun k => by
  cases k <;> infer_instance
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


