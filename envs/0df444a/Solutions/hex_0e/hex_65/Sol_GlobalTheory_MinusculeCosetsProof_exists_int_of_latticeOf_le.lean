-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.exists_int_of_latticeOf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:52:43.206411+00:00
-- url     : https://prove2.me/submissions/6ffc1989-97e6-418a-b0d7-2c5c4bd86bd2

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution {g g' : GL (Fin n) F} (h : latticeOf O g' ≤ latticeOf O g) :
    ∃ A : Matrix (Fin n) (Fin n) O,
      ((g⁻¹ * g' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = A.map (algebraMap O F) := by
  have : ∀ j : Fin n, ∃ v : Fin n → O,
      (g : Matrix (Fin n) (Fin n) F) *ᵥ (fun i => algebraMap O F (v i)) =
        (g' : Matrix (Fin n) (Fin n) F) *ᵥ
          (fun i => algebraMap O F ((Pi.single j 1 : Fin n → O) i)) := fun j =>
    (mem_latticeOf O _ _).1 (h ((mem_latticeOf O _ _).2 ⟨_, rfl⟩))
  choose v hv using this
  refine ⟨Matrix.of fun i j => v j i, ?_⟩
  have h2 : (g : Matrix (Fin n) (Fin n) F) *
      (Matrix.of fun i j => v j i).map (algebraMap O F) = g' := by
    ext i j
    have := congrFun (hv j) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, apply_ite] using this
  rw [Units.val_mul, ← h2, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
end GlobalTheory.MinusculeCosetsProof
