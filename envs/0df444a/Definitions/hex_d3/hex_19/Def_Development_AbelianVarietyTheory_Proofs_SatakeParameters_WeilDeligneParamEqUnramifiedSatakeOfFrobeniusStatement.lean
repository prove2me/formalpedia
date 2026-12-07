-- Prove2me | Definitions.hex_d3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamEqUnramifiedSatakeOfFrobeniusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamEqUnramifiedSatakeOfFrobeniusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:29:46.646438+00:00
-- url     : https://prove2.me/theorems/d31972fc-8e3f-5761-945f-f4294c9acc95
-- title:
--   Weil Deligne Param Eq Unramified Satake Of Frobenius Statement
-- statement:
--   Definitions and structural lemmas for Weil Deligne Param Eq Unramified Satake Of Frobenius Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParamEqUnramifiedSatakeOfFrobeniusStatement.lean

import Mathlib
import Definitions.hex_73.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamEqUnramifiedSatakeOfFrobenius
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


