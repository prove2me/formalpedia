-- Prove2me | Definitions.hex_98.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairPartnerInverseTransposeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairPartnerInverseTransposeStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:39:24.584563+00:00
-- url     : https://prove2.me/theorems/982eb02b-94b6-5039-86d2-ba9b0e49c46b
-- title:
--   Unitary Pair Partner Inverse Transpose Statement
-- statement:
--   Definitions and structural lemmas for Unitary Pair Partner Inverse Transpose Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryPairPartnerInverseTransposeStatement.lean

import Mathlib
import Definitions.hex_4f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairPartnerInverseTranspose
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


