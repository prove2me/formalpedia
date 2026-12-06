-- Prove2me | Definitions.hex_f7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteEmbeddingMemStabilizerAuxiliaryLattice
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteEmbeddingMemStabilizerAuxiliaryLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:49:01.585261+00:00
-- url     : https://prove2.me/theorems/f7abf97b-5678-54c2-aa08-fced4c1bd9d7
-- title:
--   Finite Embedding Mem Stabilizer Auxiliary Lattice
-- statement:
--   Definitions and structural lemmas for Finite Embedding Mem Stabilizer Auxiliary Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteEmbeddingMemStabilizerAuxiliaryLattice.lean

import Mathlib
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowShiftEq
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.LastVertexInv GlobalTheory.LastVertexMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
namespace GlobalTheory.FinEmbLat
open Matrix
open scoped nonZeroDivisors TensorProduct
variable {D : D7}
variable {A B : HSp D} {c : ℕ} {ε : D.host.E}
end GlobalTheory.FinEmbLat
namespace GlobalTheory.FinEmbLat
open Matrix
end GlobalTheory.FinEmbLat


