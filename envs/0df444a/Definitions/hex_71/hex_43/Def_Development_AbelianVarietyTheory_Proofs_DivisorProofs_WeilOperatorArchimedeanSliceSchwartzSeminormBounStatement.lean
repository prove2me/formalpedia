-- Prove2me | Definitions.hex_71.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorArchimedeanSliceSchwartzSeminormBounStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorArchimedeanSliceSchwartzSeminormBounStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T15:15:24.469114+00:00
-- url     : https://prove2.me/theorems/714304e3-178e-5295-91fb-79cfdc4b024d
-- title:
--   Weil Operator Archimedean Slice Schwartz Seminorm Boun Statement
-- statement:
--   Definitions and structural lemmas for Weil Operator Archimedean Slice Schwartz Seminorm Boun Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorArchimedeanSliceSchwartzSeminormBounStatement.lean

import Mathlib
import Definitions.hex_fe.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorArchimedeanSliceSchwartzSeminormBoun
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical


