-- Prove2me | Definitions.hex_05.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumAdelicReadingEqOfTwoBaseChangeDecompsOnCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumAdelicReadingEqOfTwoBaseChangeDecompsOnCoverStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:28:59.600919+00:00
-- url     : https://prove2.me/theorems/05716d18-c6c5-5e4e-9553-3fc59dd5aa0c
-- title:
--   Sum Adelic Reading Eq Of Two Base Change Decomps On Cover Statement
-- statement:
--   Definitions and structural lemmas for Sum Adelic Reading Eq Of Two Base Change Decomps On Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumAdelicReadingEqOfTwoBaseChangeDecompsOnCoverStatement.lean

import Mathlib
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumAdelicReadingEqOfTwoBaseChangeDecompsOnCover
import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar


