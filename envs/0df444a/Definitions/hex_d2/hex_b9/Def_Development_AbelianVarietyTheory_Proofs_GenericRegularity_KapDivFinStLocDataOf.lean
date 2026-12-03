-- Prove2me | Definitions.hex_d2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapDivFinStLocDataOf
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapDivFinStLocDataOf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T00:31:34.617058+00:00
-- url     : https://prove2.me/theorems/d2b9c78d-ea05-5466-9884-22e1f84c2b3b
-- title:
--   Kap Div Fin St Loc Data Of
-- statement:
--   Definitions and structural lemmas for Kap Div Fin St Loc Data Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/KapDivFinStLocDataOf.lean

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapFgTrdeg
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_DivFinOfTrdeg
import Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsContinuousOnEmbeddings
import Definitions.hex_c4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsLinearIndependentDIffTrdegAdjoinEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FrameNorm GlobalTheory.Reg
namespace GlobalTheory.Reg
end GlobalTheory.Reg


