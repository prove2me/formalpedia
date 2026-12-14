-- Prove2me | Definitions.hex_d3.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEqZeroOffSubgroupOfSelfTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEqZeroOffSubgroupOfSelfTwistStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:06:44.661597+00:00
-- url     : https://prove2.me/theorems/d31b7c37-7d7b-5e01-9fe8-bec0d6ece589
-- title:
--   Trace Eq Zero Off Subgroup Of Self Twist Statement
-- statement:
--   Definitions and structural lemmas for Trace Eq Zero Off Subgroup Of Self Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TraceEqZeroOffSubgroupOfSelfTwistStatement.lean

import Mathlib
import Definitions.hex_4e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TraceEqZeroOffSubgroupOfSelfTwist
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


