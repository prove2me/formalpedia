-- Prove2me | Definitions.hex_ca.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGridRouteKernelEqDetCharactersMulThetaKerneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGridRouteKernelEqDetCharactersMulThetaKerneStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:26:41.771646+00:00
-- url     : https://prove2.me/theorems/ca6d4726-791f-50aa-a180-2999fdbf240c
-- title:
--   Theta Grid Route Kernel Eq Det Characters Mul Theta Kerne Statement
-- statement:
--   Definitions and structural lemmas for Theta Grid Route Kernel Eq Det Characters Mul Theta Kerne Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGridRouteKernelEqDetCharactersMulThetaKerneStatement.lean

import Mathlib
import Definitions.hex_31.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGridRouteKernelEqDetCharactersMulThetaKerne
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


