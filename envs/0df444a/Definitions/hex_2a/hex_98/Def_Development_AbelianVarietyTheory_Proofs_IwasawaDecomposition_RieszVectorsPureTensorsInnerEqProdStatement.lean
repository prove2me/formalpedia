-- Prove2me | Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RieszVectorsPureTensorsInnerEqProdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RieszVectorsPureTensorsInnerEqProdStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:41:16.117332+00:00
-- url     : https://prove2.me/theorems/2a980616-7565-5562-b0f3-6bc29c25595c
-- title:
--   Riesz Vectors Pure Tensors Inner Eq Prod Statement
-- statement:
--   Definitions and structural lemmas for Riesz Vectors Pure Tensors Inner Eq Prod Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RieszVectorsPureTensorsInnerEqProdStatement.lean

import Mathlib
import Definitions.hex_62.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RieszVectorsPureTensorsInnerEqProd
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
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


