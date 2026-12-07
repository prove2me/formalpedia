-- Prove2me | Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseLevelRowOfNonzeroGoodRowsPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseLevelRowOfNonzeroGoodRowsPartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:03:24.282259+00:00
-- url     : https://prove2.me/theorems/06160f06-5a0b-59fa-8054-6de7c6d0afe9
-- title:
--   Exists Base Level Row Of Nonzero Good Rows Part Statement
-- statement:
--   Definitions and structural lemmas for Exists Base Level Row Of Nonzero Good Rows Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBaseLevelRowOfNonzeroGoodRowsPartStatement.lean

import Mathlib
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBaseLevelRowOfNonzeroGoodRowsPart
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3


