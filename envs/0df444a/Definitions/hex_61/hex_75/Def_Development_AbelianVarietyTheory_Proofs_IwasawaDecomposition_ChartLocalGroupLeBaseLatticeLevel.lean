-- Prove2me | Definitions.hex_61.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupLeBaseLatticeLevel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLocalGroupLeBaseLatticeLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:56:36.996835+00:00
-- url     : https://prove2.me/theorems/6175647f-efc8-581d-b9d1-c4950f5cfa6d
-- title:
--   Chart Local Group Le Base Lattice Level
-- statement:
--   Definitions and structural lemmas for Chart Local Group Le Base Lattice Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartLocalGroupLeBaseLatticeLevel.lean

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepBeforeClNonempty
import Definitions.hex_45.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartTies3Site
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TC
end GlobalTheory.Mem.Col2.TC
end


