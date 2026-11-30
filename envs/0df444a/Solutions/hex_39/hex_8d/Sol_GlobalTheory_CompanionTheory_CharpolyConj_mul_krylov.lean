-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CharpolyConj.mul_krylov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:28:25.903148+00:00
-- url     : https://prove2.me/submissions/02fc81ae-a584-427c-8ea5-fcf2fc9376e4

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_03.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitDetKrylovMatrixOfSeparable
import Definitions.hex_c4.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetTraceFourthProperty
import Theorems.hex_94.hex_8b.Thm_GlobalTheory_CompanionTheory_CharpolyConj_pow_mulVec_eq
import Theorems.hex_0a.hex_41.Thm_GlobalTheory_LeviDesc_Krylov_krylov_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.LeviDesc.Krylov
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CharpolyConj
namespace GlobalTheory.CompanionTheory.CharpolyConj
theorem _root_.solution {F : Type} [CommRing F] [Nontrivial F] {r : ℕ} (y : Matrix (Fin r) (Fin r) F) (e : Fin r → F) :
    y * krylov y e = krylov y e * compan y.charpoly := by
  ext i j
  have hl : (y * krylov y e) i j = Matrix.mulVec (y ^ ((j : ℕ) + 1)) e i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  rw [hl, Matrix.mul_apply]
  by_cases hj : (j : ℕ) + 1 = r
  · simp only [compan, Matrix.of_apply, if_pos hj, krylov_apply]
    rw [hj, pow_mulVec_eq y e, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [mul_comm]
  · have hlt : (j : ℕ) + 1 < r := lt_of_le_of_ne j.2 hj
    simp only [compan, Matrix.of_apply, if_neg hj, krylov_apply]
    rw [Finset.sum_eq_single (⟨(j : ℕ) + 1, hlt⟩ : Fin r)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ (j : ℕ) + 1 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h
end GlobalTheory.CompanionTheory.CharpolyConj
