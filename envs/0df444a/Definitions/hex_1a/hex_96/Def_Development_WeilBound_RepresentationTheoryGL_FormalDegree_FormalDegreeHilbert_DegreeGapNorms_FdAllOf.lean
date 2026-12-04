-- Prove2me | Definitions.hex_1a.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_DegreeGapNorms_FdAllOf
-- name    : Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_DegreeGapNorms_FdAllOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:11.677246+00:00
-- url     : https://prove2.me/theorems/1a96c97d-7b99-5804-8a4b-c321ec7b54f5
-- title:
--   Fd All Of
-- statement:
--   Definitions and structural lemmas for Fd All Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/DegreeGapNorms/FdAllOf.lean

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_17.hex_ab.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DiscreteSeriesSU_GapInv
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace
namespace PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
end PositivityTheory.RgFd


