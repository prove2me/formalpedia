-- Prove2me | Definitions.hex_69.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:51:20.98507+00:00
-- url     : https://prove2.me/theorems/6960183d-3138-53b9-8563-fcd6d5af2d9c
-- title:
--   Small Place Block Bound Statement
-- statement:
--   Definitions and structural lemmas for Small Place Block Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallPlaceBlockBoundStatement.lean

import Mathlib
import Definitions.hex_16.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallPlaceBlockBound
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


