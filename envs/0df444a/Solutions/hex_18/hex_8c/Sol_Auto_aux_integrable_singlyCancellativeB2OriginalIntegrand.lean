-- Prove2me | solution 1 for Auto.aux_integrable_singlyCancellativeB2OriginalIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:30.829247+00:00
-- url     : https://prove2.me/submissions/6ef58cdc-020c-4e4d-80cf-ef6564c61530

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
public import Theorems.hex_70.hex_18.Thm_Auto_aux_prismTailSplitEquiv_apply
public import Theorems.hex_0a.hex_30.Thm_Auto_aux_measurePreserving_prismTailSplit
public import Theorems.hex_ff.hex_a8.Thm_Auto_aux_coordinateSum_eraseVector
public import Theorems.hex_a8.hex_4b.Thm_Auto_aux_measurable_prismPullback
public import Theorems.hex_aa.hex_73.Thm_Auto_aux_measurePreserving_prismPullbackSkew
public import Theorems.hex_8a.hex_7a.Thm_Auto_aux_measurePreserving_prismCoordinates
public import Theorems.hex_73.hex_1a.Thm_Auto_aux_prismCoordinates_kernelArguments
public import Theorems.hex_0e.hex_2a.Thm_Auto_aux_prismPoint_eq_prismPullbackCoordinates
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
theorem _root_.solution (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k < n) (rho : KKernel k) (hrho : MemW0 rho)
    (F : SchwartzMap (RealVector n) ℝ) :
    Integrable (aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F) := by
  classical
  let I := (Fin k → Fin 2) × Fin 2
  let a : I := (fun _ => 0, 0)
  let P : I → ((RealVector k × ℝ) × RealVector n) → ℝ := fun hi w =>
    F (aux_prismPullback n k hkn.le hi.1 (0 : Fin (n - k + 1)) w.1.1 w.1.2 w.2)
  let D : ((RealVector k × ℝ) × RealVector n) → ℝ := fun w =>
    |rho w.1| * P a w
  let R : ((RealVector k × ℝ) × RealVector n) → ℝ := fun w =>
    ∏ hi ∈ (Finset.univ.erase a), P hi w
  let C : ℝ := ∏ hi ∈ (Finset.univ.erase a), SchwartzMap.seminorm ℝ 0 0 F
  let H : ((RealVector k × ℝ) × RealVector n) → ℝ := fun w =>
    |rho w.1| * ∏ hi : I, P hi w
  have hPmeas (hi : I) : Measurable (P hi) := by
    dsimp [P]
    exact F.continuous.measurable.comp
      (aux_measurable_prismPullback n k hkn.le hi.1 (0 : Fin (n - k + 1)))
  have hHmeas : Measurable H := by
    dsimp [H]
    exact ((aux_memW0_abs hrho).aux_continuous.measurable.comp measurable_fst).mul
      (Finset.measurable_fun_prod Finset.univ (fun hi _ => hPmeas hi))
  have hRbound (w : ((RealVector k × ℝ) × RealVector n)) : ‖R w‖ ≤ C := by
    dsimp [R, C]
    calc
      ‖∏ hi ∈ Finset.univ.erase a, P hi w‖ ≤
          ∏ hi ∈ Finset.univ.erase a, ‖P hi w‖ := Finset.norm_prod_le _ _
      _ ≤ ∏ hi ∈ Finset.univ.erase a, SchwartzMap.seminorm ℝ 0 0 F := by
          gcongr with hi hhi
          exact F.norm_le_seminorm ℝ _
  have hfactor (w : ((RealVector k × ℝ) × RealVector n)) : H w = D w * R w := by
    dsimp [H, D, R]
    rw [← Finset.mul_prod_erase Finset.univ (fun hi => P hi w) (Finset.mem_univ a)]
    ring
  have hbound (w : ((RealVector k × ℝ) × RealVector n)) : ‖H w‖ ≤ C * ‖D w‖ := by
    rw [hfactor]
    calc
      ‖D w * R w‖ = ‖D w‖ * ‖R w‖ := norm_mul _ _
      _ ≤ ‖D w‖ * C := mul_le_mul_of_nonneg_left (hRbound w) (norm_nonneg _)
      _ = C * ‖D w‖ := mul_comm _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k)) :=
    isAddHaarMeasure_volume_pi (Fin k)
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector k × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hrhoInt : Integrable (fun u : RealVector k × ℝ => |rho u|) :=
    aux_memW0_integrable_of_addHaar (aux_memW0_abs hrho)
  have hFint : Integrable (F : RealVector n → ℝ) := F.integrable
  have hTensorInt : Integrable (fun w : (RealVector k × ℝ) × RealVector n =>
      |rho w.1| * F w.2) :=
    hrhoInt.mul_prod hFint
  have hD : Integrable D := by
    have hmp := aux_measurePreserving_prismPullbackSkew n k hkn.le a.1
      (0 : Fin (n - k + 1))
    have hcomp := hmp.integrable_comp_of_integrable hTensorInt
    have hD_eq : D =
        (fun w : (RealVector k × ℝ) × RealVector n => |rho w.1| * F w.2) ∘
          fun p : (RealVector k × ℝ) × RealVector n =>
            (p.1, aux_prismPullback n k hkn.le a.1
              (0 : Fin (n - k + 1)) p.1.1 p.1.2 p.2) := by
      rfl
    rw [hD_eq]
    exact hcomp
  have hH : Integrable H := by
    have hDom : Integrable (fun w => C * ‖D w‖) := hD.norm.const_mul C
    exact hDom.mono' hHmeas.aestronglyMeasurable (ae_of_all _ hbound)
  let e : ((RealVector k × ℝ) × RealVector n) ≃ᵐ
      RealVector k × (ℝ × RealVector n) := MeasurableEquiv.prodAssoc
  let T : ((RealVector k × ℝ) × RealVector n) →
      (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) := fun w =>
    let p := aux_prismCoordinates n k hkn.le (e w)
    (p.1, aux_prismTailSplitEquiv (n - k) 0 p.2)
  let O := aux_singlyCancellativeB2OriginalIntegrand n k hk hkn.le rho F
  have hOmeas : Measurable O := by
    have hpointCont (h : Fin k → Fin 2) : Continuous
        (fun p : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) =>
          concatVector n k hkn.le (cubeCorner p.1 h) p.2.2) := by
      apply continuous_pi
      intro i
      unfold concatVector
      split_ifs with hi
      · unfold cubeCorner
        split_ifs <;> fun_prop
      · fun_prop
    have hprodCont : Continuous
        (fun p : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) =>
          (∏ h : Fin k → Fin 2,
            F (concatVector n k hkn.le (cubeCorner p.1 h) p.2.2)) ^ 2) := by
      exact (continuous_finsetProd Finset.univ
        (fun h _ => F.continuous.comp (hpointCont h))).pow 2
    have hargCont : Continuous
        (fun p : (RealVector k × RealVector k) × (ℝ × RealVector (n - k)) =>
          (p.1.2 - p.1.1, coordinateSum p.1.1 + p.2.1 + coordinateSum p.2.2)) := by
      have hu : Continuous (fun p : (RealVector k × RealVector k) ×
          (ℝ × RealVector (n - k)) => p.1.2 - p.1.1) :=
        (continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)
      have hs : Continuous (fun p : (RealVector k × RealVector k) ×
          (ℝ × RealVector (n - k)) =>
          coordinateSum p.1.1 + p.2.1 + coordinateSum p.2.2) :=
        (((aux_continuous_coordinateSum k).comp (continuous_fst.comp continuous_fst)).add
          (continuous_fst.comp continuous_snd)).add
          ((aux_continuous_coordinateSum (n - k)).comp (continuous_snd.comp continuous_snd))
      exact hu.prodMk hs
    dsimp [O, aux_singlyCancellativeB2OriginalIntegrand]
    exact ((aux_memW0_abs hrho).aux_continuous.measurable.comp hargCont.measurable).mul
      hprodCont.measurable
  have hprism : MeasurePreserving (aux_prismCoordinates n k hkn.le) volume volume :=
    aux_measurePreserving_prismCoordinates n k hkn.le
  have htail : MeasurePreserving
      (Prod.map (id : RealVector k × RealVector k → RealVector k × RealVector k)
        (aux_prismTailSplitEquiv (n - k) 0)) volume volume := by
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure (RealVector k × RealVector k))).prod
        (aux_measurePreserving_prismTailSplit (n - k) 0)
  have hAssoc : MeasurePreserving e volume volume :=
    volume_preserving_prodAssoc
  have hT : MeasurePreserving T volume volume := by
    change MeasurePreserving
      ((Prod.map (id : RealVector k × RealVector k → RealVector k × RealVector k)
        (aux_prismTailSplitEquiv (n - k) 0)) ∘ aux_prismCoordinates n k hkn.le ∘ e)
      volume volume
    exact htail.comp (hprism.comp hAssoc)
  have hOH : O ∘ T = H := by
    funext w
    rcases w with ⟨⟨u, s⟩, z⟩
    let p := aux_prismCoordinates n k hkn.le (u, (s, z))
    have hsum : coordinateSum p.1.1 +
        (aux_prismTailSplitEquiv (n - k) 0 p.2).1 +
          coordinateSum (aux_prismTailSplitEquiv (n - k) 0 p.2).2 =
        coordinateSum p.1.1 + coordinateSum p.2 := by
      rw [aux_prismTailSplitEquiv_apply, aux_coordinateSum_eraseVector]
      ring
    have hkernel : (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) = (u, s) := by
      exact aux_prismCoordinates_kernelArguments n k hkn.le u s z
    have hpoint (h : Fin k → Fin 2) :
        concatVector n k hkn.le (cubeCorner p.1 h)
          (aux_prismTailSplitEquiv (n - k) 0 p.2).2 =
        aux_prismPullback n k hkn.le h (0 : Fin (n - k + 1)) u s z := by
      rw [aux_prismTailSplitEquiv_apply]
      change prismPoint hk hkn.le p.1 p.2 h (0 : Fin (n - k + 1)) = _
      exact aux_prismPoint_eq_prismPullbackCoordinates n k hk hkn.le u s z h 0
    have hprod :
        (∏ h : Fin k → Fin 2,
          F (concatVector n k hkn.le (cubeCorner p.1 h)
            (aux_prismTailSplitEquiv (n - k) 0 p.2).2)) =
          ∏ h : Fin k → Fin 2,
            F (aux_prismPullback n k hkn.le h (0 : Fin (n - k + 1)) u s z) := by
      apply Finset.prod_congr rfl
      intro h _
      exact congrArg F (hpoint h)
    have hdup : (∏ hi : I, P hi ((u, s), z)) =
        (∏ h : Fin k → Fin 2,
          F (aux_prismPullback n k hkn.le h (0 : Fin (n - k + 1)) u s z)) ^ 2 := by
      rw [Fintype.prod_prod_type]
      simp only [Fin.prod_univ_two, P, pow_two]
      rw [Finset.prod_mul_distrib]
    dsimp [O, T, e, H, Function.comp_def]
    change |rho (p.1.2 - p.1.1,
      coordinateSum p.1.1 + (aux_prismTailSplitEquiv (n - k) 0 p.2).1 +
        coordinateSum (aux_prismTailSplitEquiv (n - k) 0 p.2).2)| *
        (∏ h : Fin k → Fin 2,
          F (concatVector n k hkn.le (cubeCorner p.1 h)
            (aux_prismTailSplitEquiv (n - k) 0 p.2).2)) ^ 2 =
      |rho (u, s)| * ∏ hi : I, P hi ((u, s), z)
    rw [hsum, hkernel, hprod, hdup]
  have hOcomp : Integrable (O ∘ T) := by
    rw [hOH]
    exact hH
  exact (hT.integrable_comp hOmeas.aestronglyMeasurable).mp hOcomp
end Auto
