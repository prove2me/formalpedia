-- Prove2me | Definitions.hex_06.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsGLMovingUnimodularPairToLastBasis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T15:20:05.53389+00:00
-- url     : https://prove2.me/theorems/061f6d2b-1a4b-5f6f-b55a-5de3aeea8d0b
-- title:
--   Exists GLMoving Unimodular Pair To Last Basis
-- statement:
--   Definitions and structural lemmas for Exists GLMoving Unimodular Pair To Last Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/ExistsGLMovingUnimodularPairToLastBasis.lean

import Mathlib
import Definitions.hex_48.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SubClosed
import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
noncomputable section
namespace GlobalTheory.UnimodTransvect
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]
theorem vecMulVec_zero' (a : m → R) : vecMulVec a (0 : m → R) = 0 := by
  ext i j
  simp [vecMulVec]
def tv (a b : m → R) (h : b ⬝ᵥ a = 0) : GL m R where
  val := 1 + vecMulVec a b
  inv := 1 - vecMulVec a b
  val_inv := by
    rw [mul_sub, mul_one, add_mul, one_mul, vecMulVec_mul_vecMulVec, h, zero_smul, vecMulVec_zero']; abel
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, vecMulVec_mul_vecMulVec, h, zero_smul, vecMulVec_zero']; abel
variable {n : ℕ}
end GlobalTheory.UnimodTransvect
end
section
open GlobalTheory.SeqCx Matrix UpperTheory.V.KL
end


