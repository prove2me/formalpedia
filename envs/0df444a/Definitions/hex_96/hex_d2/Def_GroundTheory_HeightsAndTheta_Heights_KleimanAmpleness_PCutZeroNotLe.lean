-- Prove2me | Definitions.hex_96.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutZeroNotLe
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutZeroNotLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-25T06:58:13.452843+00:00
-- url     : https://prove2.me/theorems/96d291ce-2a9e-49e3-9b92-6c73dc38eab7
-- title:
--   PCut Zero Not Le
-- statement:
--   Definitions and structural lemmas for PCut Zero Not Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCutZeroNotLe.lean

import Mathlib
import Definitions.hex_e1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutZeroNotLeSt
import Definitions.hex_6f.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PZeroIdealChart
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
universe u w
section CutZeroNotLeAux
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end CutZeroNotLeAux
end
end GroundTheory.Heights₂.Heights.Kleiman


