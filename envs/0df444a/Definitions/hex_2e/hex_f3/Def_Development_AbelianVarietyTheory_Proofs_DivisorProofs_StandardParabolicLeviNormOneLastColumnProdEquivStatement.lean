-- Prove2me | Definitions.hex_2e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquivStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquivStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T06:55:36.344435+00:00
-- url     : https://prove2.me/theorems/2ef3a0db-a459-5783-9a3b-22827aa1c029
-- title:
--   Standard Parabolic Levi Norm One Last Column Prod Equiv Statement
-- statement:
--   Definitions and structural lemmas for Standard Parabolic Levi Norm One Last Column Prod Equiv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicLeviNormOneLastColumnProdEquivStatement.lean

import Mathlib
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquiv
import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)


