-- Prove2me | Definitions.hex_9d.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CellMassesAgainstLevelVolumesLargeDepthStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CellMassesAgainstLevelVolumesLargeDepthStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:55:12.951487+00:00
-- url     : https://prove2.me/theorems/9deba705-b1f1-5cc0-bacc-a01cf4e5e45f
-- title:
--   Cell Masses Against Level Volumes Large Depth Statement
-- statement:
--   Definitions and structural lemmas for Cell Masses Against Level Volumes Large Depth Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CellMassesAgainstLevelVolumesLargeDepthStatement.lean

import Mathlib
import Definitions.hex_c9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CellMassesAgainstLevelVolumesLargeDepth
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar


