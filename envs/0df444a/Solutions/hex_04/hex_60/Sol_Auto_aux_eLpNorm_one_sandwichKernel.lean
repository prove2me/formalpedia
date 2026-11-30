-- Prove2me | solution 1 for Auto.aux_eLpNorm_one_sandwichKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:47.174742+00:00
-- url     : https://prove2.me/submissions/07b510ef-7b55-42f2-ae6f-afdcb6a93268

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_85.hex_2d.Thm_Auto_aux_integral_abs_gammaGaussian
public import Theorems.hex_02.hex_e0.Thm_Auto_aux_sandwich_factor
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (X : DoubleSequence γ.k) (i : Fin γ.k) (j : ℤ) (hX : Integrable (X i j)) :
    eLpNorm (sandwichKernel γ X i j) 1 volume = eLpNorm (X i j) 1 volume := by
  classical
  let A : Fin γ.k → RealPlane → ℝ := fun m =>
    if m < i then gammaGaussian γ m j else
      if i < m then gammaGaussian γ m (j - 1) else X i j
  have hA (m : Fin γ.k) : Integrable (A m) := by
    by_cases hmi : m < i
    · simpa [A, hmi] using
        (aux_memW0_integrable_of_addHaar (aux_gammaGaussian_memW0 γ m j))
    by_cases him : i < m
    · simpa [A, hmi, him] using
        (aux_memW0_integrable_of_addHaar (aux_gammaGaussian_memW0 γ m (j - 1)))
    have hEq : m = i := by omega
    subst m
    simpa [A] using hX
  let P : (Fin γ.k → RealPlane) → ℝ := fun x => ∏ m, A m (x m)
  have hP : Integrable P := by
    exact Integrable.fintype_prod_dep hA
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin γ.k)
  have he := MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin γ.k)
  have hFP : (sandwichKernel γ X i j) ∘ e = P := by
    funext x
    change
      (∏ m ∈ Finset.univ.filter (fun m => m < i), gammaGaussian γ m j (x m)) *
          X i j (x i) *
        ∏ m ∈ Finset.univ.filter (fun m => i < m), gammaGaussian γ m (j - 1) (x m) =
      ∏ m, A m (x m)
    symm
    simp only [A, ite_apply]
    exact aux_sandwich_factor i
      (fun m => gammaGaussian γ m j (x m))
      (fun m => gammaGaussian γ m (j - 1) (x m))
      (fun m => X i j (x m))
  have hK : Integrable (sandwichKernel γ X i j) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    rw [hFP]
    exact hP
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hK,
    eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hX]
  apply congrArg ENNReal.ofReal
  have hprod : (∏ m, ∫ x : RealPlane, |A m x|) = ∫ x : RealPlane, |X i j x| := by
    calc
      (∏ m, ∫ x : RealPlane, |A m x|) = ∫ x : RealPlane, |A i x| := by
        apply Finset.prod_eq_single i
        · intro m hm hmi
          rcases lt_or_gt_of_ne hmi with hlt | hgt
          · simpa [A, hlt] using aux_integral_abs_gammaGaussian γ m j
          · have hnot : ¬ m < i := not_lt_of_ge hgt.le
            simpa [A, hnot, hgt] using aux_integral_abs_gammaGaussian γ m (j - 1)
        · simp
      _ = ∫ x : RealPlane, |X i j x| := by simp [A]
  have hchange : (∫ x : Fin γ.k → RealPlane,
      ‖sandwichKernel γ X i j (e x)‖) =
      ∫ y, ‖sandwichKernel γ X i j y‖ :=
    he.integral_comp e.measurableEmbedding (fun y => ‖sandwichKernel γ X i j y‖)
  calc
    (∫ y, ‖sandwichKernel γ X i j y‖) =
        ∫ x : Fin γ.k → RealPlane, ‖sandwichKernel γ X i j (e x)‖ := hchange.symm
    _ = ∫ x : Fin γ.k → RealPlane, |P x| := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [show sandwichKernel γ X i j (e x) = P x from congrFun hFP x]
      rw [Real.norm_eq_abs]
    _ = ∫ x : Fin γ.k → RealPlane, ∏ m, |A m (x m)| := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [P]
      rw [Finset.abs_prod]
    _ = ∏ m, ∫ x : RealPlane, |A m x| := by
      simpa only using
        (MeasureTheory.integral_fintype_prod_volume_eq_prod
          (fun m => fun x : RealPlane => |A m x|))
    _ = ∫ x : RealPlane, |X i j x| := hprod
    _ = ∫ x : RealPlane, ‖X i j x‖ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
end Auto
