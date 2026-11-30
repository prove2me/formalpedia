-- Prove2me | Definitions.hex_43.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdNotMemPrimeOfForall
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdNotMemPrimeOfForall
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T01:06:26.561128+00:00
-- url     : https://prove2.me/theorems/4361813f-ec26-5aa9-96b5-146f34b159c3
-- title:
--   Prod Not Mem Prime Of Forall
-- statement:
--   Definitions and structural lemmas for Prod Not Mem Prime Of Forall, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ProdNotMemPrimeOfForall.lean

import Mathlib
import Definitions.hex_27.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherLast
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
section Between
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
end Between
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


