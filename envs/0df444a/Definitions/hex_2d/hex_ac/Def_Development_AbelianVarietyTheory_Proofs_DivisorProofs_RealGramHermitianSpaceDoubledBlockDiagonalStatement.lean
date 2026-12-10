-- Prove2me | Definitions.hex_2d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealGramHermitianSpaceDoubledBlockDiagonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealGramHermitianSpaceDoubledBlockDiagonalStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T10:15:45.067857+00:00
-- url     : https://prove2.me/theorems/2dac1266-8f8d-5522-8af0-b0c94ab30536
-- title:
--   Real Gram Hermitian Space Doubled Block Diagonal Statement
-- statement:
--   Definitions and structural lemmas for Real Gram Hermitian Space Doubled Block Diagonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealGramHermitianSpaceDoubledBlockDiagonalStatement.lean

import Mathlib
import Definitions.hex_2f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealGramHermitianSpaceDoubledBlockDiagonal
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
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


