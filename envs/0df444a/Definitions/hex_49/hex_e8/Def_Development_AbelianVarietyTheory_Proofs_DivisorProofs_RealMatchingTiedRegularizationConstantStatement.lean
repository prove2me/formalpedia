-- Prove2me | Definitions.hex_49.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMatchingTiedRegularizationConstantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMatchingTiedRegularizationConstantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:20:42.815044+00:00
-- url     : https://prove2.me/theorems/49e8bf94-f984-57d9-9b4a-5380673ae05e
-- title:
--   Real Matching Tied Regularization Constant Statement
-- statement:
--   Definitions and structural lemmas for Real Matching Tied Regularization Constant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealMatchingTiedRegularizationConstantStatement.lean

import Mathlib
import Definitions.hex_86.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMatchingTiedRegularizationConstant
import Definitions.hex_8b.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RegConst
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.ConstRatio (Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw


