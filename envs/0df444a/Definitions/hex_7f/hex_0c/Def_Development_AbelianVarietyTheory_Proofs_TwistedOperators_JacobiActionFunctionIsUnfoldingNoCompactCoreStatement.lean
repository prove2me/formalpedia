-- Prove2me | Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionFunctionIsUnfoldingNoCompactCoreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionFunctionIsUnfoldingNoCompactCoreStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T03:13:02.960341+00:00
-- url     : https://prove2.me/theorems/7f0cc1f0-6e7e-58dc-9a5f-aafaff3c69a8
-- title:
--   Jacobi Action Function Is Unfolding No Compact Core Statement
-- statement:
--   Definitions and structural lemmas for Jacobi Action Function Is Unfolding No Compact Core Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobiActionFunctionIsUnfoldingNoCompactCoreStatement.lean

import Mathlib
import Definitions.hex_4d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionFunctionIsUnfoldingNoCompactCore
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc


