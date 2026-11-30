-- Prove2me | Definitions.hex_c5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntrinsicIndexBoundOfFiniteNetHypotheses
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_IntrinsicIndexBoundOfFiniteNetHypotheses
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:03:04.495885+00:00
-- url     : https://prove2.me/theorems/c5ce1fc2-2147-5dc6-ae93-51571addb647
-- title:
--   Intrinsic Index Bound Of Finite Net Hypotheses
-- statement:
--   Definitions and structural lemmas for Intrinsic Index Bound Of Finite Net Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IntrinsicIndexBoundOfFiniteNetHypotheses.lean

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_29.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DeepSubMulSecNorm
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFormFamilyHypothesesChangedSecondNormStatement
import Definitions.hex_4b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SecNormOfNetIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
namespace GlobalTheory.FinalJoin
end GlobalTheory.FinalJoin


