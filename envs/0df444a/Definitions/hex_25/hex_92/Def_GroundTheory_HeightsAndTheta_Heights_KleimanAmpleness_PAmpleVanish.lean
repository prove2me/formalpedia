-- Prove2me | Definitions.hex_25.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleVanish
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleVanish
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-25T06:27:23.894795+00:00
-- url     : https://prove2.me/theorems/259202cb-1b74-4b97-8bdd-8a76bbe6716e
-- title:
--   PAmple Vanish
-- statement:
--   Definitions and structural lemmas for PAmple Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PAmpleVanish.lean

import Mathlib
import Definitions.hex_b5.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsSnapper
import Definitions.hex_64.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsTildeVanish
import Definitions.hex_7c.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleCechSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
section Tilde
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
end Tilde
end
end GroundTheory.Heights₂.Heights.Kleiman


