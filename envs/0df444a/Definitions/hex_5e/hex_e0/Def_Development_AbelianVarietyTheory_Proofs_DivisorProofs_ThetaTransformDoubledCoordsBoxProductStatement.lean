-- Prove2me | Definitions.hex_5e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformDoubledCoordsBoxProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformDoubledCoordsBoxProductStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:28.441817+00:00
-- url     : https://prove2.me/theorems/5ee07f71-de18-543a-ade2-2c621296706d
-- title:
--   Theta Transform Doubled Coords Box Product Statement
-- statement:
--   Definitions and structural lemmas for Theta Transform Doubled Coords Box Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTransformDoubledCoordsBoxProductStatement.lean

import Mathlib
import Definitions.hex_c3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformDoubledCoordsBoxProduct
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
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


