-- Prove2me | Definitions.hex_1c.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_DegreeGapNorms_GapNorm
-- name    : Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_DegreeGapNorms_GapNorm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T17:24:15.350151+00:00
-- url     : https://prove2.me/theorems/1cfb0776-da2c-557a-89c1-09a10b45eb31
-- title:
--   Gap Norm
-- statement:
--   Definitions and structural lemmas for Gap Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/DegreeGapNorms/GapNorm.lean

import Definitions.hex_ab.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_HlamStable
import Definitions.hex_1a.hex_e1.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_DegreeGapNorms_DegPsi
import Definitions.hex_86.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_FdCons
import Definitions.hex_a9.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_FormulaF
import Definitions.hex_00.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_IsDSSigLam
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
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


