-- Prove2me | solution 1 for Auto.scaleKernel_memLp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:10:30.943134+00:00
-- url     : https://prove2.me/submissions/8450e701-2332-491d-aa73-ea52fc4b9807

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {χ : ℝ → ℝ} (hχ : MemLp χ 2 volume)
    {t : ℝ} (ht : 0 < t) : MemLp (scaleKernel t χ) 2 volume := by
  let m : ℝ → ℝ := fun x ↦ t⁻¹ * x
  have hm : AEMeasurable m volume := by
    dsimp [m]
    fun_prop
  have hmap : Measure.map m volume = ENNReal.ofReal t • volume := by
    rw [show m = fun x : ℝ ↦ t⁻¹ * x by rfl,
      Real.map_volume_mul_left (inv_ne_zero ht.ne')]
    simp [abs_of_pos ht]
  have hχscaled : MemLp χ 2 (ENNReal.ofReal t • volume) :=
    hχ.smul_measure (by simp)
  have hχmap : MemLp χ 2 (Measure.map m volume) := by
    rw [hmap]
    exact hχscaled
  have hmeas : AEStronglyMeasurable (χ ∘ m) volume := by
    apply AEStronglyMeasurable.comp_aemeasurable hχmap.aestronglyMeasurable
    exact hm
  have hnorm : eLpNorm (χ ∘ m) 2 volume < ∞ := by
    rw [← eLpNorm_map_measure hχmap.aestronglyMeasurable hm, hmap]
    exact hχscaled.2
  have hcomp : MemLp (χ ∘ m) 2 volume := ⟨hmeas, hnorm⟩
  have heq : scaleKernel t χ = (t⁻¹) • (χ ∘ m) := by
    funext x
    simp [scaleKernel, m, Pi.smul_apply]
  rw [heq]
  exact hcomp.const_smul _
end Auto
