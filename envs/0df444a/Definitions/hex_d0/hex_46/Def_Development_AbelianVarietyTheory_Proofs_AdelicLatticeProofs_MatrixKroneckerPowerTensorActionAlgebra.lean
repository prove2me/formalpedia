-- Prove2me | Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:09:38.738656+00:00
-- url     : https://prove2.me/theorems/d046359c-7303-4d14-aa47-174b824ff80c
-- title:
--   Matrix Kronecker Power Tensor Action Algebra
-- statement:
--   Definitions and structural lemmas for Matrix Kronecker Power Tensor Action Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/MatrixKroneckerPowerTensorActionAlgebra.lean

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
namespace GlobalTheory.ClassFin
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Type} [CommRing R]
end
end GlobalTheory.ClassFin


