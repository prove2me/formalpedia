-- Prove2me | Definitions.hex_82.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeShift
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeShift
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-25T06:15:17.26372+00:00
-- url     : https://prove2.me/theorems/8210c414-769a-4e78-92aa-e42d589b8523
-- title:
--   PTilde Shift
-- statement:
--   Definitions and structural lemmas for PTilde Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PTildeShift.lean

import Mathlib
import Definitions.hex_de.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TildeShiftSt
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


