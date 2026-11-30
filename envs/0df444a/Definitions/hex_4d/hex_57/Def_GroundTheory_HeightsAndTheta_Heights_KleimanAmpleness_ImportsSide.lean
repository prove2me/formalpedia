-- Prove2me | Definitions.hex_4d.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSide
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSide
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T23:30:05.612369+00:00
-- url     : https://prove2.me/theorems/4d57b37b-faa7-5da0-95ec-a25d6c49f2e0
-- title:
--   Imports Side
-- statement:
--   Definitions and structural lemmas for Imports Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ImportsSide.lean

import Mathlib
import Definitions.hex_09.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherExtra
import Definitions.hex_78.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PReindexDim
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


