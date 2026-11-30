-- Prove2me | Definitions.hex_a2.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsSemisimpleRepOfDetLawOfIsAlgClosed
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ExistsSemisimpleRepOfDetLawOfIsAlgClosed
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:54:27.707818+00:00
-- url     : https://prove2.me/theorems/a2a374b3-866c-4d07-b849-dae9d223f78f
-- title:
--   Exists Semisimple Rep Of Det Law Of Is Alg Closed
-- statement:
--   Definitions and structural lemmas for Exists Semisimple Rep Of Det Law Of Is Alg Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/ExistsSemisimpleRepOfDetLawOfIsAlgClosed.lean

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_bf.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DFaithfulSs
import Definitions.hex_66.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DFactor
import Definitions.hex_a7.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DPull
import Definitions.hex_42.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DProd
import Definitions.hex_2f.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DMatrix
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
def bdRep {k ι κ : Type} [CommRing k] [Fintype κ] [DecidableEq κ] (m : ι → Type) [∀ i, Fintype (m i)]
    [∀ i, DecidableEq (m i)] (p : κ → ι) :
    (∀ i, Matrix (m i) (m i) k) →ₐ[k] Matrix (Σ j, m (p j)) (Σ j, m (p j)) k where
  toFun x := Matrix.blockDiagonal' fun j => x (p j)
  map_one' := Matrix.blockDiagonal'_one
  map_mul' x y := Matrix.blockDiagonal'_mul (fun j => x (p j)) (fun j => y (p j))
  map_zero' := Matrix.blockDiagonal'_zero
  map_add' x y := Matrix.blockDiagonal'_add (fun j => x (p j)) (fun j => y (p j))
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [← Matrix.blockDiagonal'_one, ← Matrix.blockDiagonal'_smul]
    rfl


