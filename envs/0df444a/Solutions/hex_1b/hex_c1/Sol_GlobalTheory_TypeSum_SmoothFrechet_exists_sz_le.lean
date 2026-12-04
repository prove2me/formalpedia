-- Prove2me | solution 1 for GlobalTheory.TypeSum.SmoothFrechet.exists_sz_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:34:46.166013+00:00
-- url     : https://prove2.me/submissions/44deb3de-0ecc-4f6e-b933-b1204353dead

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
import Theorems.hex_0a.hex_2f.Thm_GlobalTheory_TypeSum_hs_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
variable {d : ℕ}
namespace GlobalTheory.TypeSum.SmoothFrechet
theorem _root_.solution (φ : Fin d → (Mx n →ₗ[ℝ] ℝ)) : ∃ C, 0 ≤ C ∧ ∀ X, sz φ X ≤ C * (1 + hs X) := by
  letI : NormedAddCommGroup (Mx n) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (Mx n) := Matrix.normedSpace
  have h1 : ∀ X : Mx n, ‖X‖ ≤ 1 + hs X := fun X =>
    (Matrix.norm_le_iff (by linarith [hs_nonneg X])).2 fun i j => by
      have : ‖X i j‖ ^ 2 ≤ hs X :=
        (Finset.single_le_sum (f := fun j => ‖X i j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i))
      nlinarith [sq_nonneg (‖X i j‖ - 1), norm_nonneg (X i j)]
  have h2 : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] ℝ),
      ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C * ‖x‖ := fun V _ _ _ f =>
    ⟨‖LinearMap.toContinuousLinearMap f‖, norm_nonneg _, (LinearMap.toContinuousLinearMap f).le_opNorm⟩
  choose C hC h using fun j => h2 (Mx n) (φ j)
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun X => ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (h j X).trans (mul_le_mul_of_nonneg_left (h1 X) (hC j))
end GlobalTheory.TypeSum.SmoothFrechet
