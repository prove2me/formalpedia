-- Prove2me | Definitions.hex_5b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrixStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrixStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:54:56.419918+00:00
-- url     : https://prove2.me/theorems/5bad78d3-f9b9-5040-b0fe-64f9103716d3
-- title:
--   Self Adjoint Level Matrix Statement
-- statement:
--   Definitions and structural lemmas for Self Adjoint Level Matrix Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SelfAdjointLevelMatrixStatement.lean

import Mathlib
import Definitions.hex_ab.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfAdjointLevelMatrix
import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf


