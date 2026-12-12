-- Prove2me | Definitions.hex_8b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDegreeCmLogPeriod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDegreeCmLogPeriod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:36:21.765958+00:00
-- url     : https://prove2.me/theorems/8b874790-1008-5605-a4d5-c1b65698e35b
-- title:
--   Frame Degree Cm Log Period
-- statement:
--   Definitions and structural lemmas for Frame Degree Cm Log Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameDegreeCmLogPeriod.lean

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmGoodReductionPointOnComponentStatement
import Definitions.hex_9a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLineDegreeEqEigenLatticeDegreeSubStatement
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore
namespace GlobalTheory.FlatCore
end GlobalTheory.FlatCore


