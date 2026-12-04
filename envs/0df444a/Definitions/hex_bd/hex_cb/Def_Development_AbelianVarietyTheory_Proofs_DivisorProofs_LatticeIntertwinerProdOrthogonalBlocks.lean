-- Prove2me | Definitions.hex_bd.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerProdOrthogonalBlocks
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerProdOrthogonalBlocks
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:43:40.515879+00:00
-- url     : https://prove2.me/theorems/bdcb93df-051d-5cbd-b2ac-7782b149cbc3
-- title:
--   Lattice Intertwiner Prod Orthogonal Blocks
-- statement:
--   Definitions and structural lemmas for Lattice Intertwiner Prod Orthogonal Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeIntertwinerProdOrthogonalBlocks.lean

import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
open scoped BigOperators
namespace GlobalTheory.BaseVacuum.ProductTheta
variable (L : PeriodPair) {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
def prodReps (S : Finset (m → ℂ)) : Finset (ι × m → ℂ) :=
  (Fintype.piFinset fun _ : ι => S).map (Equiv.curry ι m ℂ).symm.toEmbedding
end GlobalTheory.BaseVacuum.ProductTheta
namespace GlobalTheory.BaseVacuum
end GlobalTheory.BaseVacuum


