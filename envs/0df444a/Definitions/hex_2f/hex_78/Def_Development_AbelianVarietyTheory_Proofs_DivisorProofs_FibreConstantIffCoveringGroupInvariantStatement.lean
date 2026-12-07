-- Prove2me | Definitions.hex_2f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreConstantIffCoveringGroupInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreConstantIffCoveringGroupInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:53.80259+00:00
-- url     : https://prove2.me/theorems/2f786e88-b85e-5870-b4c4-e1fe718a5c0c
-- title:
--   Fibre Constant Iff Covering Group Invariant Statement
-- statement:
--   Definitions and structural lemmas for Fibre Constant Iff Covering Group Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreConstantIffCoveringGroupInvariantStatement.lean

import Mathlib
import Definitions.hex_3a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreConstantIffCoveringGroupInvariant
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal


