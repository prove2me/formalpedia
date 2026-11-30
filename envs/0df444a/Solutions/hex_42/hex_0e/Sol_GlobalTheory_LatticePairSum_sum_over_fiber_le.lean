-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.sum_over_fiber_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:58:41.017475+00:00
-- url     : https://prove2.me/submissions/c2dde6f8-b0c2-4587-ac23-2eb81a4fa4a1

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_45.hex_c0.Thm_GlobalTheory_LatticePairSum_index_range_ne_zero
import Theorems.hex_eb.hex_51.Thm_GlobalTheory_LatticePairSum_index_range_transpose
import Theorems.hex_57.hex_60.Thm_GlobalTheory_LatticePairSum_exists_dual
import Theorems.hex_3b.hex_c3.Thm_GlobalTheory_LatticePairSum_lat_le_of_range_transpose_le
import Theorems.hex_b7.hex_32.Thm_GlobalTheory_T_sum_sublattice_index_rpow_le_solomon


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
variable [Finite (IsLocalRing.ResidueField O)]
namespace GlobalTheory.LatticePairSum
theorem _root_.solution (σ : ℝ) (hσ : (r : ℝ) - 1 < σ) (B : Matrix (Fin r) (Fin r) O)
    (hB : B.det ≠ 0) (S : Finset (GL (Fin r) K))
    (hinj : ∀ g ∈ S, ∀ g' ∈ S, lat O K (g : Matrix (Fin r) (Fin r) K) =
      lat O K (g' : Matrix (Fin r) (Fin r) K) → g = g')
    (hS : ∀ g ∈ S, (lat O K (g : Matrix (Fin r) (Fin r) K)).comap (incl O K r) =
      LinearMap.range B.mulVecLin) :
    ∑ g ∈ S, (((stdLat O K r).toAddSubgroup.relIndex
        (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup : ℕ) : ℝ) ^ (-σ) ≤
      ∏ i ∈ Finset.range r,
        (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ ((i : ℝ) - σ))⁻¹ := by
  classical
  choose! A hA₁ hA₂ hA₃ using fun g (hg : g ∈ S) => exists_dual B hB g (hS g hg)
  let f : GL (Fin r) K → Submodule O (Fin r → O) :=
    fun g => LinearMap.range (A g).transpose.mulVecLin
  have hf : Set.InjOn f S := fun g hg g' hg' he => by
    have hg₀ : g ∈ S := hg
    have hg₁ : g' ∈ S := hg'
    refine hinj g hg₀ g' hg₁ (le_antisymm ?_ ?_)
    · exact lat_le_of_range_transpose_le B hB g g' _ _ (hA₁ g hg₀) (hA₁ g' hg₁) he.ge
    · exact lat_le_of_range_transpose_le B hB g' g _ _ (hA₁ g' hg₁) (hA₁ g hg₀) he.le
  calc ∑ g ∈ S, (((stdLat O K r).toAddSubgroup.relIndex
        (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup : ℕ) : ℝ) ^ (-σ)
      = ∑ g ∈ S, (((f g).toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        rw [hA₃ g hg]
        simp only [f]
        rw [index_range_transpose _ (hA₂ g hg)]
    _ = ∑ N ∈ S.image f, ((N.toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) :=
        (Finset.sum_image (f := fun N : Submodule O (Fin r → O) => ((N.toAddSubgroup.index : ℕ) : ℝ) ^ (-σ)) hf).symm
    _ ≤ _ := GlobalTheory.T.sum_sublattice_index_rpow_le_solomon O r σ hσ _ (by
        intro N hN
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hN
        exact index_range_ne_zero _ (by rw [Matrix.det_transpose]; exact hA₂ g hg))
end GlobalTheory.LatticePairSum
