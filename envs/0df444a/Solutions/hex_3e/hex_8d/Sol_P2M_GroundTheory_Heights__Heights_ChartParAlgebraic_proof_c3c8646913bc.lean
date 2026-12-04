-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartParAlgebraic_proof_c3c8646913bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:29:57.898836+00:00
-- url     : https://prove2.me/submissions/49964319-4b63-4ed3-b5f0-afee51796ecb

import Mathlib
import Definitions.hex_50.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartPointSeparable
import Definitions.hex_f7.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChartParAlgebraic
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.ChartParAlgebraic
namespace GroundTheory.Heights₂.Heights.ChartParAlgebraic
theorem _root_.solution : ChartParAlgebraic.Statement := by
  intro F _ n e K L _ _ _ _ _ _ u t η hu hη hrel hchart j₀ hη0
  generalize hz : (fun m => η m * (η j₀)⁻¹) = z
  have hzm : ∀ m, z m = η m * (η j₀)⁻¹ := fun m => by rw [← hz]
  have hz0 : z j₀ = 1 := by rw [hzm, mul_inv_cancel₀ hη0]
  set A₀ := Algebra.adjoin F (Set.range z) with hA₀
  set B := Algebra.adjoin A₀ (Set.range fun p : Fin e × {j : Fin n // j ≠ j₀} =>
    algebraMap K L (u (p.1, p.2.1))) with hB
  have hzB : ∀ m, z m ∈ B := fun m =>
    Subalgebra.algebraMap_mem B (⟨z m, Algebra.subset_adjoin ⟨m, rfl⟩⟩ : A₀)
  have hwB : ∀ p : Fin e × {j : Fin n // j ≠ j₀}, algebraMap K L (u (p.1, p.2.1)) ∈ B :=
    fun p => Algebra.subset_adjoin ⟨p, rfl⟩
  have hFB : ∀ c : F, algebraMap F L c ∈ B := fun c => by
    rw [IsScalarTower.algebraMap_apply F A₀ L]
    exact Subalgebra.algebraMap_mem B _
  have huB : ∀ p : Fin e × Fin n, algebraMap K L (u p) ∈ B := by
    rintro ⟨i, j⟩
    by_cases hj : j = j₀
    · rw [hj]
      have hsum : ∑ j, algebraMap K L (u (i, j)) * z j = 0 := by
        simp only [hzm, ← mul_assoc, ← Finset.sum_mul, hrel i, zero_mul]
      have h1 := Finset.add_sum_erase Finset.univ (fun j => algebraMap K L (u (i, j)) * z j)
        (Finset.mem_univ j₀)
      simp only [hz0, mul_one] at h1
      rw [hsum, ← eq_neg_iff_add_eq_zero] at h1
      rw [h1]
      refine neg_mem (Subalgebra.sum_mem _ fun j' hj' => Subalgebra.mul_mem _ ?_ (hzB j'))
      exact hwB (i, ⟨j', Finset.ne_of_mem_erase hj'⟩)
    · exact hwB (i, ⟨j, hj⟩)
  have hmem : ∀ b ∈ B, IsAlgebraic B b := fun b hb => isAlgebraic_algebraMap (⟨b, hb⟩ : B)
  have hη0alg : IsAlgebraic B (η j₀) := by
    have hs : ∑ m, algebraMap F L (t m) * z m = (η j₀)⁻¹ := by
      simp only [hzm, ← mul_assoc, ← Finset.sum_mul, hchart, one_mul]
    have h2 : IsAlgebraic B (∑ m, algebraMap F L (t m) * z m) :=
      hmem _ (Subalgebra.sum_mem _ fun m _ => Subalgebra.mul_mem _ (hFB (t m)) (hzB m))
    have := h2.inv
    rwa [hs, inv_inv] at this
  have hηalg : ∀ m, IsAlgebraic B (η m) := fun m => by
    have hm : η m = z m * η j₀ := by rw [hzm, inv_mul_cancel_right₀ hη0]
    rw [hm]
    exact (hmem _ (hzB m)).mul hη0alg
  have hK : ∀ c : K, IsAlgebraic B (algebraMap K L c) := fun c => by
    have hc : c ∈ IntermediateField.adjoin F (Set.range u) := by rw [hu]; trivial
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact hmem _ (huB p)
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply F K L]
      exact hmem _ (hFB x)
    | add x y _ _ hx hy =>
      rw [map_add]
      exact hx.add hy
    | inv x _ hx =>
      rw [map_inv₀]
      exact hx.inv
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact hx.mul hy
  refine ⟨fun y => ?_⟩
  have hy : y ∈ IntermediateField.adjoin K (Set.range η) := by rw [hη]; trivial
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact hηalg m
  | algebraMap x => exact hK x
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ hx => exact hx.inv
  | mul x y _ _ hx hy => exact hx.mul hy
end GroundTheory.Heights₂.Heights.ChartParAlgebraic
