-- Prove2me | Definitions.hex_06.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumAdjointNegSourceKernelsAgreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumAdjointNegSourceKernelsAgreeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T05:09:42.166476+00:00
-- url     : https://prove2.me/theorems/06eb40b9-5eaf-5997-831c-ffa6d2a46f1d
-- title:
--   Weil Datum Adjoint Neg Source Kernels Agree Statement
-- statement:
--   Definitions and structural lemmas for Weil Datum Adjoint Neg Source Kernels Agree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumAdjointNegSourceKernelsAgreeStatement.lean

import Mathlib
import Definitions.hex_42.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumAdjointNegSourceKernelsAgree
import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExternalProductOnHermitianSumSmulLeft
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
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV GlobalTheory.RouteSeesaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw


