-- Prove2me | solution 1 for Auto.aux_gammaBoundaryProduct_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:03:15.252993+00:00
-- url     : https://prove2.me/submissions/75e5f260-9685-4eab-93e7-fdea893aeb6a

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_a7.hex_26.Thm_Auto_aux_gammaGaussian_memW0
public import Theorems.hex_97.hex_52.Thm_Auto_MemW0_aux_comp_continuousLinearEquiv_between_of_integrable_radius
public import Theorems.hex_49.hex_be.Thm_Auto_MemW0_aux_fintype_tensor_comp_injective
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_f9.hex_33.Thm_P2M_Auto_aux_integrable_wienerEnvelope_of_integrable__1e1fced5a7d3


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) (j : ℤ) :
    MemW0 (aux_gammaBoundaryProduct γ j) := by
  let e : EuclideanSpace ℝ (Fin γ.k) ≃L[ℝ] RealVector γ.k :=
    EuclideanSpace.equiv (Fin γ.k) ℝ
  let e2 : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] RealPlane :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let f : ∀ i : Fin γ.k, EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i z => gammaGaussian γ i j (e2 z)
  let π : ∀ i : Fin γ.k,
      (EuclideanSpace ℝ (Fin γ.k) × EuclideanSpace ℝ (Fin γ.k)) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) := fun i =>
    e2.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.proj i).comp
          (e.toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin γ.k))
              (EuclideanSpace ℝ (Fin γ.k))))).prod
        ((ContinuousLinearMap.proj i).comp
          (e.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin γ.k))
              (EuclideanSpace ℝ (Fin γ.k))))))
  have hf : ∀ i, MemW0 (f i) := by
    intro i
    exact aux_memW0_comp_continuousLinearEquiv (aux_gammaGaussian_memW0 γ i j) e2
  have hπ : Function.Injective (ContinuousLinearMap.pi π) := by
    intro u v huv
    apply Prod.ext
    · apply e.injective
      funext i
      have hi := congrFun huv i
      have hi' := congrArg e2 hi
      change (e u.1 i, e u.2 i) = (e v.1 i, e v.2 i) at hi'
      exact congrArg Prod.fst hi'
    · apply e.injective
      funext i
      have hi := congrFun huv i
      have hi' := congrArg e2 hi
      change (e u.1 i, e u.2 i) = (e v.1 i, e v.2 i) at hi'
      exact congrArg Prod.snd hi'
  have hE : MemW0 (fun uv :
      EuclideanSpace ℝ (Fin γ.k) × EuclideanSpace ℝ (Fin γ.k) =>
      ∏ i, f i (π i uv)) :=
    MemW0.aux_fintype_tensor_comp_injective hf π hπ
  let : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin γ.k))) := by infer_instance
  let : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin γ.k) × EuclideanSpace ℝ (Fin γ.k))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector γ.k)) :=
    isAddHaarMeasure_volume_pi (Fin γ.k)
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector γ.k × RealVector γ.k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hraw : MemW0 (fun y : RealVector γ.k × RealVector γ.k =>
      (∏ i, f i (π i ((e.prodCongr e).symm y)))) :=
    hE.aux_comp_continuousLinearEquiv_between_of_integrable_radius
      (e.prodCongr e).symm
      (aux_integrable_wienerEnvelope_of_integrable' hE.1 zero_lt_one (norm_nonneg _) hE.2)
  convert hraw using 1
  funext y
  unfold aux_gammaBoundaryProduct
  apply Finset.prod_congr rfl
  intro i hi
  simp [f, π, e, e2]
end Auto
