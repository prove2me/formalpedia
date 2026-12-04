-- Prove2me | solution 1 for GlobalTheory.GLp.ParInd.blk_val
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T14:51:36.642567+00:00
-- url     : https://prove2.me/submissions/1e07a819-a622-4501-b611-7890ff64c6c7

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.ParInd
variable {g : ℕ} [Fact g.Prime] {a b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W]
variable {π : Representation ℂ (GL (Fin (a + b)) ℚ_[g]) V} {σ : Representation ℂ (GL (Fin a) ℚ_[g]) W}
  {ν₁ ν₂ : ℚ_[g]ˣ →* ℂˣ} {Λ : V →ₗ[ℂ] W} {χ : (ZMod g)ˣ →* ℂˣ}
theorem solution (x : Gn g a) (y : Gn g b) : (blk a b (a + b) x y).val = dg x.val y.val := by
  have hu : IsUnit (dg x.val y.val) := by
    have hE : dg x.val y.val = (Matrix.fromBlocks x.val 0 0 y.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
      rcases s with s | s <;> rcases t with t | t <;>
        simp [dg, Formalism.MainNotions.ArithmeticCylinders.entN, s.isLt, t.isLt]
    rw [hE, Matrix.isUnit_iff_isUnit_det, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
    exact (Matrix.isUnits_det_units x).mul (Matrix.isUnits_det_units y)
  show (toG (dg x.val y.val)).val = dg x.val y.val
  unfold toG
  rw [dif_pos hu]
  rfl
