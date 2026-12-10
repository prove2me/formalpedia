-- Prove2me | Definitions.hex_1a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteKernelEqCharMulThetaKernelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteKernelEqCharMulThetaKernelStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T09:07:53.043866+00:00
-- url     : https://prove2.me/theorems/1a6ff0ad-ea3a-5db0-b5a1-d262ba0febce
-- title:
--   Small Route Kernel Eq Char Mul Theta Kernel Statement
-- statement:
--   Definitions and structural lemmas for Small Route Kernel Eq Char Mul Theta Kernel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SmallRouteKernelEqCharMulThetaKernelStatement.lean

import Mathlib
import Definitions.hex_b5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmallRouteKernelEqCharMulThetaKernel
import Mathlib
import Definitions.hex_c7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsGridFr
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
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
open GlobalTheory.RouteSeesaw GlobalTheory.ChainFr
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw


