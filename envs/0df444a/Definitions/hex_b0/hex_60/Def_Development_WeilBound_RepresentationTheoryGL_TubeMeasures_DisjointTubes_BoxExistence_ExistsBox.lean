-- Prove2me | Definitions.hex_b0.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_BoxExistence_ExistsBox
-- name    : Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_BoxExistence_ExistsBox
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:44:41.146724+00:00
-- url     : https://prove2.me/theorems/b06091a0-17ae-5387-a513-7615668432bc
-- title:
--   Exists Box
-- statement:
--   Definitions and structural lemmas for Exists Box, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/TubeMeasures/DisjointTubes/BoxExistence/ExistsBox.lean

import Definitions.hex_a6.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_LowSt
import Definitions.hex_1e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMeasureFinitePartPreimage
import Definitions.hex_2a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousRealComponentHomUnitaryAdelic
import Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNormLtOne
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open MeasureTheory Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace MainStatements.Tam.B
end MainStatements.Tam.B
namespace MainStatements.Tam
end MainStatements.Tam
end


