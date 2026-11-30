-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.sum_index_pairs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:24:44.293237+00:00
-- url     : https://prove2.me/submissions/f710817d-172a-474b-8c88-98d64424f02d

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Theorems.hex_ac.hex_4e.Thm_GlobalTheory_LatticePairSum_exists_matrix_of_index_ne_zero
import Theorems.hex_34.hex_87.Thm_GlobalTheory_LatticePairSum_relIndex_stdLat
import Theorems.hex_42.hex_0e.Thm_GlobalTheory_LatticePairSum_sum_over_fiber_le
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
namespace GlobalTheory.LatticePairSum
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (σ : ℝ), (r : ℝ) - 1 < σ → ∀ C : Finset (GL (Fin r) K), (∀ g ∈ C, ∀ g' ∈ C, (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((g : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) = (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((g' : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) → g = g') → ∑ g ∈ C, (((((Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((g : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O)).toAddSubgroup.relIndex (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).toAddSubgroup : ℕ) : ℝ) * (((Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).toAddSubgroup.relIndex ((Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((g : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O)).toAddSubgroup : ℕ) : ℝ)) ^ (-σ) ≤ (∏ i ∈ Finset.range r, (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ ((i : ℝ) - σ))⁻¹) ^ 2 := by
  intro O K _ _ _ _ _ _ _ r σ hσ C hC
  classical
  change ∑ g ∈ C, ((((lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup.relIndex
      (stdLat O K r).toAddSubgroup : ℕ) : ℝ) *
    (((stdLat O K r).toAddSubgroup.relIndex
      (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup : ℕ) : ℝ)) ^ (-σ) ≤ _
  generalize hZ : (∏ i ∈ Finset.range r,
    (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ ((i : ℝ) - σ))⁻¹) = Z
  have hZ0 : 0 ≤ Z := by
    have := GlobalTheory.T.sum_sublattice_index_rpow_le_solomon O r σ hσ ∅ (by simp)
    simpa [hZ] using this
  let Mg : GL (Fin r) K → Submodule O (Fin r → O) :=
    fun g => (lat O K (g : Matrix (Fin r) (Fin r) K)).comap (incl O K r)
  have hI : ∀ g : GL (Fin r) K, (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup.relIndex
      (stdLat O K r).toAddSubgroup = (Mg g).toAddSubgroup.index := fun g => by
    rw [relIndex_stdLat]
    rfl
  let I2 : GL (Fin r) K → ℝ := fun g => (((stdLat O K r).toAddSubgroup.relIndex
      (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup : ℕ) : ℝ) ^ (-σ)
  have hterm : ∀ g : GL (Fin r) K, ((((lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup.relIndex
      (stdLat O K r).toAddSubgroup : ℕ) : ℝ) *
    (((stdLat O K r).toAddSubgroup.relIndex
      (lat O K (g : Matrix (Fin r) (Fin r) K)).toAddSubgroup : ℕ) : ℝ)) ^ (-σ) =
      (((Mg g).toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * I2 g := fun g => by
    rw [hI, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hzero : ∀ g : GL (Fin r) K, (Mg g).toAddSubgroup.index = 0 →
      (((Mg g).toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * I2 g = 0 := by
    intro g hg
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have : Subsingleton (Fin 0 → O) := inferInstance
      rw [AddSubgroup.index_eq_zero_iff_infinite] at hg
      exact absurd hg (by simp [not_infinite_iff_finite]; infer_instance)
    · have hσ0 : 0 < σ := by
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        linarith
      rw [hg, Nat.cast_zero, Real.zero_rpow (by linarith), zero_mul]
  simp only [hterm]
  let C' := C.filter fun g => (Mg g).toAddSubgroup.index ≠ 0
  have h1 : ∑ g ∈ C, (((Mg g).toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * I2 g =
      ∑ g ∈ C', (((Mg g).toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * I2 g := by
    exact (Finset.sum_filter_of_ne (p := fun g => (Mg g).toAddSubgroup.index ≠ 0)
      fun g _ hne hg => hne (hzero g hg)).symm
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := C') (t := C'.image Mg) (g := Mg)
    (fun g hg => Finset.mem_image_of_mem _ hg)]
  have hfib : ∀ M ∈ C'.image Mg, ∑ g ∈ C' with Mg g = M,
      (((Mg g).toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * I2 g ≤
      ((M.toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * Z := by
    intro M hM
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hM
    have hne : (Mg g₀).toAddSubgroup.index ≠ 0 := (Finset.mem_filter.1 hg₀).2
    obtain ⟨B, hB, hBM⟩ := exists_matrix_of_index_ne_zero _ hne
    have h2 : ∑ g ∈ C' with Mg g = Mg g₀,
        (((Mg g).toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * I2 g =
        (((Mg g₀).toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * ∑ g ∈ C' with Mg g = Mg g₀, I2 g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [(Finset.mem_filter.1 hg).2]
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [← hZ]
    refine sum_over_fiber_le σ hσ B hB _ ?_ ?_
    · intro g hg g' hg' he
      exact hC g (Finset.mem_filter.1 (Finset.mem_filter.1 hg).1).1 g'
        (Finset.mem_filter.1 (Finset.mem_filter.1 hg').1).1 he
    · intro g hg
      rw [hBM]
      exact (Finset.mem_filter.1 hg).2
  calc _ ≤ ∑ M ∈ C'.image Mg, ((M.toAddSubgroup.index : ℕ) : ℝ) ^ (-σ) * Z :=
        Finset.sum_le_sum hfib
    _ = (∑ M ∈ C'.image Mg, ((M.toAddSubgroup.index : ℕ) : ℝ) ^ (-σ)) * Z :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ Z * Z := by
        refine mul_le_mul_of_nonneg_right ?_ hZ0
        rw [← hZ]
        refine GlobalTheory.T.sum_sublattice_index_rpow_le_solomon O r σ hσ _ ?_
        intro M hM
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hM
        exact (Finset.mem_filter.1 hg).2
    _ = Z ^ 2 := (sq Z).symm
end GlobalTheory.LatticePairSum
