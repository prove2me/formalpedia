-- Prove2me | Definitions.hex_27.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteKernelLeftInvariantRationalUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteKernelLeftInvariantRationalUnitaryStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T14:05:34.916256+00:00
-- url     : https://prove2.me/theorems/27b7fcbe-7ba5-5f78-ae61-c412a94c3c30
-- title:
--   Small Route Kernel Left Invariant Rational Unitary Statement
-- statement:
--   Definitions and structural lemmas for Small Route Kernel Left Invariant Rational Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallRouteKernelLeftInvariantRationalUnitaryStatement.lean

import Mathlib
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallRouteKernelLeftInvariantRationalUnitary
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


