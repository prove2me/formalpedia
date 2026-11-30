-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.mk_eq_of_latticeOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:03:28.948618+00:00
-- url     : https://prove2.me/submissions/07498c89-3db0-4094-b4f1-e31c7e02cdae

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Theorems.hex_0e.hex_65.Thm_GlobalTheory_MinusculeCosetsProof_exists_int_of_latticeOf_le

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
theorem _root_.solution (hinj : Function.Injective (algebraMap O F)) {g g' : GL (Fin n) F}
    (h : latticeOf O g = latticeOf O g') :
    (QuotientGroup.mk g : GL (Fin n) F ⧸ integralGL O F n) = QuotientGroup.mk g' := by
  rw [QuotientGroup.eq]
  obtain ⟨A, hA⟩ := exists_int_of_latticeOf_le h.ge
  obtain ⟨B, hB⟩ := exists_int_of_latticeOf_le h.le
  have hAB : A * B = 1 := by
    apply Matrix.map_injective hinj
    simp only [Matrix.map_mul]
    rw [← hA, ← hB, ← Units.val_mul]
    simp
  have hBA : B * A = 1 := by
    apply Matrix.map_injective hinj
    simp only [Matrix.map_mul]
    rw [← hA, ← hB, ← Units.val_mul]
    simp
  refine ⟨⟨A, B, hAB, hBA⟩, ?_⟩
  ext1
  exact hA.symm
end GlobalTheory.MinusculeCosetsProof
