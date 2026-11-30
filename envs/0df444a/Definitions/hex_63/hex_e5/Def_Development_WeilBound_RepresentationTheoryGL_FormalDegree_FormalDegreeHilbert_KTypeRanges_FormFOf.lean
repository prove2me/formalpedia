-- Prove2me | Definitions.hex_63.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_KTypeRanges_FormFOf
-- name    : Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_KTypeRanges_FormFOf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T15:58:51.962549+00:00
-- url     : https://prove2.me/theorems/63e5fc8e-f926-5c9d-a0c1-28de7a164da3
-- title:
--   Form FOf
-- statement:
--   Definitions and structural lemmas for Form FOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/KTypeRanges/FormFOf.lean

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
namespace PositivityTheory.RgFd
open ReciprocityTheory.ChartRestriction.DS
end PositivityTheory.RgFd


