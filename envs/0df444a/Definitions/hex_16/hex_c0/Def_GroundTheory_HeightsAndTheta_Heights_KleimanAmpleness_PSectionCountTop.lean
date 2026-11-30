-- Prove2me | Definitions.hex_16.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountTop
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountTop
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-25T06:25:30.363609+00:00
-- url     : https://prove2.me/theorems/16c0da2b-6c71-4df9-9c2f-473852a6183d
-- title:
--   PSection Count Top
-- statement:
--   Definitions and structural lemmas for PSection Count Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSectionCountTop.lean

import Mathlib
import Definitions.hex_bc.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountTopSt
import Definitions.hex_48.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleDimSt
import Definitions.hex_9b.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleDegreeSt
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
open MvPolynomial Filter
noncomputable section
universe u w
section Sections
variable {k : Type u} [Field k] {Ω : Type w} [Field Ω] [Algebra k Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
end Sections
end
end GroundTheory.Heights₂.Heights.Kleiman


