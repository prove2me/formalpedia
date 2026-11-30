-- Prove2me | Definitions.hex_a8.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutDimLower
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCutDimLower
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-25T06:36:22.070906+00:00
-- url     : https://prove2.me/theorems/a8316495-222f-4c78-a4a3-81fa45a52b3a
-- title:
--   PCut Dim Lower
-- statement:
--   Definitions and structural lemmas for PCut Dim Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PCutDimLower.lean

import Mathlib
import Definitions.hex_d3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutDimLowerSt
import Definitions.hex_6f.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PZeroIdealChart
import Definitions.hex_49.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistBundleToSubSystem
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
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
section CutDimLowerAux
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
end CutDimLowerAux
end
end GroundTheory.Heights₂.Heights.Kleiman


