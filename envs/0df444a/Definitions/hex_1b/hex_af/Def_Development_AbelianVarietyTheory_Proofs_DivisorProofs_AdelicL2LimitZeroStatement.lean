-- Prove2me | Definitions.hex_1b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicL2LimitZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicL2LimitZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:44:02.333791+00:00
-- url     : https://prove2.me/theorems/1bafe2b6-2674-5713-9e3a-5f9a9a7f7861
-- title:
--   Adelic L2 Limit Zero Statement
-- statement:
--   Definitions and structural lemmas for Adelic L2 Limit Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicL2LimitZeroStatement.lean

import Mathlib
import Definitions.hex_f6.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicL2LimitZero
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleJoinZero
import Definitions.hex_a8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrArchPairAdeleJoin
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


