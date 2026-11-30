-- Prove2me | solution 1 for Auto.aux_normASum_kernel_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:36:37.240128+00:00
-- url     : https://prove2.me/submissions/cae431e7-581f-4893-925c-4c2b1756fe2a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_49.hex_be.Thm_Auto_MemW0_aux_fintype_tensor_comp_injective
public import Theorems.hex_ef.hex_51.Thm_Auto_SchwartzMap_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) :
    MemW0 (fun uv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) ↦
      ∏ i, f i (uv.1 + (uv.2 0) • WithLp.toLp 2 (Pi.single i (1 : ℝ)))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let rawE : E ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let rawE1 : E1 ≃L[ℝ] (Fin 1 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)
  let r : E × E1 →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp
      rawE1.toContinuousLinearMap).comp
        (ContinuousLinearMap.snd ℝ E E1)
  let rawmaps : ∀ i : Fin n, (E × E1) →L[ℝ] (Fin n → ℝ) := fun i ↦
    rawE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E E1) +
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single i (1 : ℝ))).comp r
  let maps : ∀ i : Fin n, (E × E1) →L[ℝ] E := fun i ↦
    rawE.symm.toContinuousLinearMap.comp (rawmaps i)
  have hf : ∀ i, MemW0 (f i) := fun i ↦ Auto.SchwartzMap.memW0 (f i)
  have hmaps : Function.Injective (ContinuousLinearMap.pi maps) := by
    intro u v huv
    have h0 := congrFun huv (⟨0, by omega⟩ : Fin n)
    have h1 := congrFun huv (⟨1, by omega⟩ : Fin n)
    have h0' := congrFun (congrArg rawE h0) (⟨1, by omega⟩ : Fin n)
    have h1' := congrFun (congrArg rawE h1) (⟨1, by omega⟩ : Fin n)
    have hr : r u = r v := by
      simp [maps, rawmaps, r] at h0' h1' ⊢
      linarith
    apply Prod.ext
    · apply rawE.injective
      funext q
      have hq := congrFun (congrArg rawE (congrFun huv q)) q
      simp [maps, rawmaps, r, hr] at hq
      linarith
    · apply rawE1.injective
      funext q
      have hq : q = 0 := Subsingleton.elim _ _
      subst q
      simpa [r] using hr
  have h := MemW0.aux_fintype_tensor_comp_injective hf maps hmaps
  convert h using 1 <;> try rfl
end Auto
