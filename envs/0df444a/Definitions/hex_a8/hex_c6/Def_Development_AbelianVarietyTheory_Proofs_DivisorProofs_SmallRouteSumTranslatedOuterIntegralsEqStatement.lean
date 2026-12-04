-- Prove2me | Definitions.hex_a8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteSumTranslatedOuterIntegralsEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteSumTranslatedOuterIntegralsEqStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T14:07:24.137855+00:00
-- url     : https://prove2.me/theorems/a8c6fd78-50a3-5f1b-8afc-230834c0cfc3
-- title:
--   Small Route Sum Translated Outer Integrals Eq Statement
-- statement:
--   Definitions and structural lemmas for Small Route Sum Translated Outer Integrals Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallRouteSumTranslatedOuterIntegralsEqStatement.lean

import Mathlib
import Definitions.hex_0f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteSumTranslatedOuterIntegralsEq
import Mathlib
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftPRouteSmall
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw


