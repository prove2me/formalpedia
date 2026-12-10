-- Prove2me | Definitions.hex_ef.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockDecompositionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockDecompositionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:27:04.342488+00:00
-- url     : https://prove2.me/theorems/ef251ccc-fda5-5050-ada7-838ebec95739
-- title:
--   Small Place Block Decomposition Statement
-- statement:
--   Definitions and structural lemmas for Small Place Block Decomposition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallPlaceBlockDecompositionStatement.lean

import Mathlib
import Definitions.hex_cf.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockDecomposition
import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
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
open NumberField IsDedekindDomain TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn
open Formalism.CohomologicalDescent.LogSmallConstantBounds (Par)
open Formalism.CohomologicalDescent.ShortWeightBounds (Wts)
open GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.FrameAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar


