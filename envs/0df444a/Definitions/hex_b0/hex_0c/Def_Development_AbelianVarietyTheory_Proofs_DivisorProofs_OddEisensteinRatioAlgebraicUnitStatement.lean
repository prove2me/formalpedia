-- Prove2me | Definitions.hex_b0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEisensteinRatioAlgebraicUnitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEisensteinRatioAlgebraicUnitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:17.682693+00:00
-- url     : https://prove2.me/theorems/b00c6ad0-0266-56bf-9151-c474e8cc31d7
-- title:
--   Odd Eisenstein Ratio Algebraic Unit Statement
-- statement:
--   Definitions and structural lemmas for Odd Eisenstein Ratio Algebraic Unit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddEisensteinRatioAlgebraicUnitStatement.lean

import Mathlib
import Definitions.hex_05.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddEisensteinRatioAlgebraicUnit
import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead


