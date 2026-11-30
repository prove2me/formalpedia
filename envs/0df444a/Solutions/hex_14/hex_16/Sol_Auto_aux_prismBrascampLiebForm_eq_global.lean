-- Prove2me | solution 1 for Auto.aux_prismBrascampLiebForm_eq_global
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:33.554082+00:00
-- url     : https://prove2.me/submissions/9c169a8d-7684-4fff-a6e4-c17ba3932da2

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_8a.hex_7a.Thm_Auto_aux_measurePreserving_prismCoordinates
public import Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments
public import Theorems.hex_0e.hex_2a.Thm_Auto_aux_prismPoint_eq_prismPullbackCoordinates
public import Theorems.hex_d6.hex_3e.Thm_Auto_aux_integrable_prismIntegrand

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
    (K : KKernel k) (hK : MemW0 K)
    (F : Fin n → SchwartzMap (RealVector n) ℝ) :
    prismBrascampLiebForm n k hk hkn K (fun i x => F i x) =
      ∫ u : RealVector k, ∫ w : ℝ × RealVector n,
        K (u, w.1) * ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (aux_prismPullback n k hkn h i u w.1 w.2) := by
  classical
  let G : (RealVector k × RealVector k) × RealVector (n - k + 1) → ℝ := fun p =>
    K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
        F (prismIndex hk hkn i) (prismPoint hk hkn p.1 p.2 h i)
  have hG : Integrable G := by
    simpa [G] using aux_integrable_prismIntegrand n k hk hkn K hK F
  have hcoords : G ∘ aux_prismCoordinates n k hkn =
      fun w : RealVector k × (ℝ × RealVector n) =>
        K (w.1, w.2.1) * ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (aux_prismPullback n k hkn h i w.1 w.2.1 w.2.2) := by
    funext w
    dsimp [G]
    rw [aux_prismCoordinates_kernelArguments n k hkn w.1 w.2.1 w.2.2]
    apply congrArg (fun P : ℝ => K (w.1, w.2.1) * P)
    rw [← Fintype.prod_prod_type'
      (fun h i => F (prismIndex hk hkn i)
        (prismPoint hk hkn (aux_prismCoordinates n k hkn w).1
          (aux_prismCoordinates n k hkn w).2 h i))]
    rw [← Fintype.prod_prod_type'
      (fun h i => F (prismIndex hk hkn i)
        (aux_prismPullback n k hkn h i w.1 w.2.1 w.2.2))]
    apply Finset.prod_congr rfl
    intro hi _
    exact congrArg (F (prismIndex hk hkn hi.2))
      (aux_prismPoint_eq_prismPullbackCoordinates n k hk hkn w.1 w.2.1 w.2.2 hi.1 hi.2)
  calc
    prismBrascampLiebForm n k hk hkn K (fun i x => F i x) =
        ∫ p : (RealVector k × RealVector k) × RealVector (n - k + 1), G p := by
          rw [show prismBrascampLiebForm n k hk hkn K (fun i x => F i x) =
              ∫ y : RealVector k × RealVector k, ∫ x : RealVector (n - k + 1), G (y, x) by
            rfl]
          simpa only [Measure.volume_eq_prod] using (integral_prod G hG).symm
    _ = ∫ w : RealVector k × (ℝ × RealVector n),
        G (aux_prismCoordinates n k hkn w) := by
          let T := aux_prismCoordinates n k hkn
          have hT : MeasurePreserving T volume volume :=
            aux_measurePreserving_prismCoordinates n k hkn
          have hchange := MeasureTheory.integral_map hT.measurable.aemeasurable
            (show AEStronglyMeasurable G ((volume : Measure (RealVector k ×
              (ℝ × RealVector n))).map T) by simpa [hT.map_eq] using hG.1)
          rw [hT.map_eq] at hchange
          simpa [T] using hchange
    _ = ∫ u : RealVector k, ∫ w : ℝ × RealVector n,
        K (u, w.1) * ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
          F (prismIndex hk hkn i) (aux_prismPullback n k hkn h i u w.1 w.2) := by
      change ∫ w : RealVector k × (ℝ × RealVector n),
        (G ∘ aux_prismCoordinates n k hkn) w = _
      rw [hcoords]
      have hglobal : Integrable (fun w : RealVector k × (ℝ × RealVector n) =>
          K (w.1, w.2.1) * ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
            F (prismIndex hk hkn i) (aux_prismPullback n k hkn h i w.1 w.2.1 w.2.2)) := by
        have hcomp :=
          (aux_measurePreserving_prismCoordinates n k hkn).integrable_comp_of_integrable hG
        change Integrable (G ∘ aux_prismCoordinates n k hkn) at hcomp
        rw [hcoords] at hcomp
        exact hcomp
      simpa only [Measure.volume_eq_prod] using
        (integral_prod (fun w : RealVector k × (ℝ × RealVector n) =>
          K (w.1, w.2.1) * ∏ h : Fin k → Fin 2, ∏ i : Fin (n - k + 1),
            F (prismIndex hk hkn i) (aux_prismPullback n k hkn h i w.1 w.2.1 w.2.2))
          hglobal)
end Auto
