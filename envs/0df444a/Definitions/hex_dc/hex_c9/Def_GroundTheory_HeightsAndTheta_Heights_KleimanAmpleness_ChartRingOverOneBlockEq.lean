-- Prove2me | Definitions.hex_dc.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEq
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:18:56.188157+00:00
-- url     : https://prove2.me/theorems/dcc9271d-7feb-56e2-ba11-fa466fec0f09
-- title:
--   Chart Ring Over One Block Eq
-- statement:
--   Definitions and structural lemmas for Chart Ring Over One Block Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean

import Mathlib
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
namespace BaseTwistSecs
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
end BaseTwistSecs
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


