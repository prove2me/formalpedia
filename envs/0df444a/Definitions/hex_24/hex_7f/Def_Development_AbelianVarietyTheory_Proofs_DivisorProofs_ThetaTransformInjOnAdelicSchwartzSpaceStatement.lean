-- Prove2me | Definitions.hex_24.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformInjOnAdelicSchwartzSpaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformInjOnAdelicSchwartzSpaceStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T04:01:43.145554+00:00
-- url     : https://prove2.me/theorems/247f3ba9-14d8-5284-a478-c89b24b88dba
-- title:
--   Theta Transform Inj On Adelic Schwartz Space Statement
-- statement:
--   Definitions and structural lemmas for Theta Transform Inj On Adelic Schwartz Space Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformInjOnAdelicSchwartzSpaceStatement.lean

import Mathlib
import Definitions.hex_14.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformInjOnAdelicSchwartzSpace
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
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


