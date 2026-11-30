-- Prove2me | solution 1 for Auto.cubeBLInequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:24:10.338584+00:00
-- url     : https://prove2.me/submissions/be4d1456-2846-4499-a1cb-a7cf96c898ab

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_d1.hex_c3.Thm_Auto_aux_measurePreserving_cubeDifferenceProd
public import Theorems.hex_8f.hex_19.Thm_Auto_aux_cubeReorderEquiv_apply
public import Theorems.hex_53.hex_c4.Thm_Auto_aux_measurePreserving_cubeReorder
public import Theorems.hex_93.hex_c2.Thm_Auto_aux_cube_corner_lintegral_le_one
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (L : CubeKernel k) (hL : MemW0 L) (F : RealVector n → ℝ) (hF : MemW0 F)
    (hFnorm : eLpNorm F ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume = 1) :
    ‖cubeBrascampLiebForm n k hk hkn L F‖ₑ ≤ eLpNorm L 1 volume := by
  classical
  let H : ((RealVector k × RealVector k) × RealVector (n - k)) → ℝ≥0∞ := fun p =>
    ‖L (p.1.2 - p.1.1) *
      (∏ h : Fin k → Fin 2,
        F (concatVector n k hkn (cubeCorner p.1 h) p.2)) ^
        (2 ^ min (n - k) 1)‖ₑ
  have hcornerHCont (h : Fin k → Fin 2) : Continuous
      (fun p : (RealVector k × RealVector k) × RealVector (n - k) =>
        concatVector n k hkn (cubeCorner p.1 h) p.2) := by
    apply continuous_pi
    intro i
    unfold concatVector
    split_ifs with hi
    · unfold cubeCorner
      split_ifs <;> fun_prop
    · fun_prop
  have hprodHCont : Continuous
      (fun p : (RealVector k × RealVector k) × RealVector (n - k) =>
        ∏ h : Fin k → Fin 2,
          F (concatVector n k hkn (cubeCorner p.1 h) p.2)) := by
    apply continuous_finsetProd Finset.univ
    intro h _
    exact hF.aux_continuous.comp (hcornerHCont h)
  have hdiffCont : Continuous
      (fun p : (RealVector k × RealVector k) × RealVector (n - k) => p.1.2 - p.1.1) := by
    fun_prop
  have hHmeas : Measurable H := by
    dsimp [H]
    exact measurable_enorm.comp
      ((hL.aux_continuous.comp hdiffCont).mul (hprodHCont.pow _)).measurable
  let Q : RealVector k × (RealVector k × RealVector (n - k)) → ℝ≥0∞ := fun p =>
    ‖(∏ h : Fin k → Fin 2,
      F (concatVector n k hkn
        (cubeCorner (p.2.1, p.2.1 + p.1) h) p.2.2)) ^
      (2 ^ min (n - k) 1)‖ₑ
  have hcornerQCont (h : Fin k → Fin 2) : Continuous
      (fun p : RealVector k × (RealVector k × RealVector (n - k)) =>
        concatVector n k hkn
          (cubeCorner (p.2.1, p.2.1 + p.1) h) p.2.2) := by
    apply continuous_pi
    intro i
    unfold concatVector
    split_ifs with hi
    · unfold cubeCorner
      split_ifs <;> fun_prop
    · fun_prop
  have hprodQCont : Continuous
      (fun p : RealVector k × (RealVector k × RealVector (n - k)) =>
        ∏ h : Fin k → Fin 2,
          F (concatVector n k hkn
            (cubeCorner (p.2.1, p.2.1 + p.1) h) p.2.2)) := by
    apply continuous_finsetProd Finset.univ
    intro h _
    exact hF.aux_continuous.comp (hcornerQCont h)
  have hQmeas : Measurable Q := by
    dsimp [Q]
    exact (hprodQCont.pow _).enorm.measurable
  let G : RealVector k × (RealVector k × RealVector (n - k)) → ℝ≥0∞ := fun p =>
    ‖L p.1‖ₑ * Q p
  have hGmeas : Measurable G := by
    dsimp [G]
    exact (measurable_enorm.comp
      (hL.aux_continuous.comp continuous_fst).measurable).mul hQmeas
  let D : ((RealVector k × RealVector k) × RealVector (n - k)) →
      ((RealVector k × RealVector k) × RealVector (n - k)) := fun p =>
    ((p.1.1, p.1.1 + p.1.2), p.2)
  have hDmp : MeasurePreserving D volume volume := by
    simpa [D] using aux_measurePreserving_cubeDifferenceProd k (n - k)
  have hHDmeas : Measurable (H ∘ D) := hHmeas.comp hDmp.measurable
  have hDE : (fun w : RealVector k × (RealVector k × RealVector (n - k)) =>
      H (D (aux_cubeReorderEquiv k (n - k) w))) = G := by
    funext w
    rcases w with ⟨u, ⟨y, x⟩⟩
    simp [H, D, G, Q, aux_cubeReorderEquiv_apply]
  have hQuMeas (u : RealVector k) :
      Measurable (fun p : RealVector k × RealVector (n - k) => Q (u, p)) :=
    hQmeas.comp (continuous_const.prodMk continuous_id).measurable
  have hQbound (u : RealVector k) :
      ∫⁻ p : RealVector k × RealVector (n - k), Q (u, p) ∂volume ≤ 1 := by
    calc
      (∫⁻ p : RealVector k × RealVector (n - k), Q (u, p) ∂volume) =
          ∫⁻ y : RealVector k, ∫⁻ x : RealVector (n - k), Q (u, (y, x)) ∂volume ∂volume := by
            simpa only [Measure.volume_eq_prod] using
              (lintegral_prod (fun p : RealVector k × RealVector (n - k) => Q (u, p))
                (hQuMeas u).aemeasurable)
      _ ≤ 1 := by
        change ∫⁻ y : RealVector k, ∫⁻ x : RealVector (n - k),
          ‖(∏ h : Fin k → Fin 2,
            F (concatVector n k hkn (cubeCorner (y, y + u) h) x)) ^
            (2 ^ min (n - k) 1)‖ₑ ∂volume ∂volume ≤ 1
        exact aux_cube_corner_lintegral_le_one n k hkn F hF hFnorm u
  have hGinner (u : RealVector k) :
      ∫⁻ p : RealVector k × RealVector (n - k), G (u, p) ∂volume ≤ ‖L u‖ₑ := by
    change ∫⁻ p : RealVector k × RealVector (n - k), ‖L u‖ₑ * Q (u, p) ∂volume ≤ ‖L u‖ₑ
    calc
      (∫⁻ p : RealVector k × RealVector (n - k), ‖L u‖ₑ * Q (u, p) ∂volume) =
          ‖L u‖ₑ * ∫⁻ p : RealVector k × RealVector (n - k), Q (u, p) ∂volume :=
        lintegral_const_mul _ (hQuMeas u)
      _ ≤ ‖L u‖ₑ * 1 := mul_le_mul_right (hQbound u) _
      _ = ‖L u‖ₑ := mul_one _
  unfold cubeBrascampLiebForm
  calc
    ‖∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k),
      L (y.2 - y.1) *
        (∏ h : Fin k → Fin 2, F (concatVector n k hkn (cubeCorner y h) x)) ^
          (2 ^ min (n - k) 1)‖ₑ ≤
        ∫⁻ y : RealVector k × RealVector k,
          ‖∫ x : RealVector (n - k),
            L (y.2 - y.1) *
              (∏ h : Fin k → Fin 2, F (concatVector n k hkn (cubeCorner y h) x)) ^
                (2 ^ min (n - k) 1)‖ₑ ∂volume :=
      enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y : RealVector k × RealVector k,
        ∫⁻ x : RealVector (n - k), H (y, x) ∂volume ∂volume := by
      apply lintegral_mono
      intro y
      change ‖∫ x : RealVector (n - k),
        L (y.2 - y.1) *
          (∏ h : Fin k → Fin 2, F (concatVector n k hkn (cubeCorner y h) x)) ^
            (2 ^ min (n - k) 1) ∂volume‖ₑ ≤
          ∫⁻ x : RealVector (n - k), ‖L (y.2 - y.1) *
            (∏ h : Fin k → Fin 2, F (concatVector n k hkn (cubeCorner y h) x)) ^
              (2 ^ min (n - k) 1)‖ₑ ∂volume
      exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ p : (RealVector k × RealVector k) × RealVector (n - k), H p ∂volume := by
      simpa only [Measure.volume_eq_prod] using
        (lintegral_prod H hHmeas.aemeasurable).symm
    _ = ∫⁻ p : (RealVector k × RealVector k) × RealVector (n - k), H (D p) ∂volume :=
      (hDmp.lintegral_comp hHmeas).symm
    _ = ∫⁻ w : RealVector k × (RealVector k × RealVector (n - k)),
        H (D (aux_cubeReorderEquiv k (n - k) w)) ∂volume := by
      simpa [Function.comp_def] using
        ((aux_measurePreserving_cubeReorder k (n - k)).lintegral_comp hHDmeas).symm
    _ = ∫⁻ w : RealVector k × (RealVector k × RealVector (n - k)), G w ∂volume := by
      rw [hDE]
    _ = ∫⁻ u : RealVector k,
        ∫⁻ p : RealVector k × RealVector (n - k), G (u, p) ∂volume ∂volume := by
      simpa only [Measure.volume_eq_prod] using
        (lintegral_prod G hGmeas.aemeasurable)
    _ ≤ ∫⁻ u : RealVector k, ‖L u‖ₑ ∂volume := by
      apply lintegral_mono
      intro u
      exact hGinner u
    _ = eLpNorm L 1 volume := (eLpNorm_one_eq_lintegral_enorm).symm
end Auto
