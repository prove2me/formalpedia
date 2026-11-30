-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.jacobian_infinityDerivation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:32:40.212131+00:00
-- url     : https://prove2.me/submissions/01e22aa5-08eb-4f62-94c0-12abdfc01a30

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c1.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_InfinityCoordAlgebraicIndependent
import Theorems.hex_88.hex_f1.Thm_CrystallineSemistableComparison_Pb_derivation_sum_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) (D : Fin (n + 1) → Derivation K R R) (B : Subalgebra K R) :
    ∀ y ∈ jacS B D id, ∃ y' ∈ jacS B (infinityDerivation t D) id, y = -(((t 0)⁻¹ : Rˣ) : R) ^ (n + 2) * y' := by
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun j k =>
    Fin.cases (fun k => -((t 0 : R) * t k)) (fun j k => if j.succ = k then (t 0 : R) else 0) j k with hC
  have hCdet : C.det = -(t 0 : R) ^ (n + 2) := by
    rw [Matrix.det_of_isUpperTriangular]
    · rw [Fin.prod_univ_succ]
      simp [hC, Finset.prod_const, pow_succ]
      ring
    · intro i k hki
      induction i using Fin.cases with
      | zero => exact absurd hki (Fin.not_lt_zero k)
      | succ i =>
        simp only [id] at hki
        simp only [hC, Matrix.of_apply, Fin.cases_succ]
        rw [if_neg (show i.succ ≠ k from fun h => by subst h; exact lt_irrefl _ hki)]
  have hM : ∀ bs : Fin (n + 1) → B, (Matrix.of fun k l => infinityDerivation t D (id k) ((bs l : R))) =
      C * Matrix.of fun k l => D (id k) ((bs l : R)) := by
    intro bs; ext j l
    simp only [Matrix.of_apply, id, Matrix.mul_apply, hC]
    induction j using Fin.cases with
    | zero => simp [infinityDerivation, derivation_sum_apply, Finset.mul_sum, mul_assoc]
    | succ j => simp [infinityDerivation]
  have huv : (t 0 : R) * (((t 0)⁻¹ : Rˣ) : R) = 1 := (t 0).mul_inv
  intro y hy
  have key : jacS B D id ≤ (jacS B (infinityDerivation t D) id).map (AddMonoidHom.mulLeft (-(((t 0)⁻¹ : Rˣ) : R) ^ (n + 2))) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨b, bs, rfl⟩
    refine ⟨(b : R) * (Matrix.of fun k l => infinityDerivation t D (id k) ((bs l : R))).det,
      AddSubgroup.subset_closure ⟨b, bs, rfl⟩, ?_⟩
    simp only [AddMonoidHom.coe_mulLeft, hM, Matrix.det_mul, hCdet]
    have hp : (((t 0)⁻¹ : Rˣ) : R) ^ (n + 2) * (t 0 : R) ^ (n + 2) = 1 := by
      rw [← mul_pow, mul_comm, huv, one_pow]
    linear_combination ((b : R) * (Matrix.of fun k l => D (id k) ((bs l : R))).det) * hp
  obtain ⟨y', hy', rfl⟩ := key hy
  exact ⟨y', hy', rfl⟩
end CrystallineSemistableComparison.Pb
