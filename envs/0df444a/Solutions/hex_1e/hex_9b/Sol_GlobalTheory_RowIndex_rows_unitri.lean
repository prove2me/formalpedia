-- Prove2me | solution 1 for GlobalTheory.RowIndex.rows_unitri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:57.206172+00:00
-- url     : https://prove2.me/submissions/2556b875-1d0f-45fc-9ade-6aebcf6acdf4

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProdLeOfIsRadical
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimeIdempotentIntegralAdeles
import Definitions.hex_e8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemConjSmulOfAdjoint
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution {R : Type} [CommRing R] {N : ℕ} (A B : Matrix (Fin N) (Fin N) R) (h : B * A = 1) (t : ℕ)
    (hB : ∀ i : Fin N, t ≤ i.1 → B i i = 1 ∧ ∀ j, j < i → B i j = 0) :
    ∀ i : Fin N, t ≤ i.1 → A i i = 1 ∧ ∀ j, j < i → A i j = 0 := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro hi
    have key : ∀ j, j ≤ i → A i j = (1 : Matrix (Fin N) (Fin N) R) i j := fun j hj => by
      rw [← h, Matrix.mul_apply, Finset.sum_eq_single i, (hB i hi).1, one_mul]
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with h1 | h1
        · rw [(hB i hi).2 l h1, zero_mul]
        · rw [(ih l h1 (hi.trans h1.le)).2 j (hj.trans_lt h1), mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    exact ⟨by rw [key i le_rfl, Matrix.one_apply_eq], fun j hj => by rw [key j hj.le, Matrix.one_apply_ne hj.ne']⟩
end GlobalTheory.RowIndex
