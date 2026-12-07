-- Prove2me | Definitions.hex_0a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondModelImageRationalStabilizerPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondModelImageRationalStabilizerPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T22:10:23.539924+00:00
-- url     : https://prove2.me/theorems/0a20ccfd-16fb-5396-9a37-be271fc972d8
-- title:
--   Second Model Image Rational Stabilizer Point Statement
-- statement:
--   Definitions and structural lemmas for Second Model Image Rational Stabilizer Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SecondModelImageRationalStabilizerPointStatement.lean

import Mathlib
import Definitions.hex_31.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondModelImageRationalStabilizerPoint
import Definitions.hex_fc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicPointInfiniteMatricesEqOneOfFinite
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


