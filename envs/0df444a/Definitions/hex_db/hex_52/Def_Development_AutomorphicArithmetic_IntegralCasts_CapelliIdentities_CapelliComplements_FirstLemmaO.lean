-- Prove2me | Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:13:14.174797+00:00
-- url     : https://prove2.me/theorems/db52854b-02d1-5b56-b240-bf8f20cc6a4d
-- title:
--   First Lemma O
-- statement:
--   Definitions and structural lemmas for First Lemma O, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CapelliComplements/FirstLemmaO.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1
namespace Bl.FirstLemmaO
noncomputable def goal1 :
  {A : Type u_1} → [inst : CommRing A] → {d : Nat} → Ideal A → Matrix (Fin d) (Fin d) A → Prop :=
  fun I M => ∀ i j, M i j ∈ I
end Bl.FirstLemmaO


