-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_scaleK_triple_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:34:47.260928+00:00
-- url     : https://prove2.me/submissions/297b4cda-15f6-4775-ac1b-2b3bc97acfb6

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_d3.hex_1f.Thm_Auto_integralFctKernelAtScale_triple_integrable


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) :
    Integrable (fun q : ℝ × (RealVector 1 × ℝ) =>
      aux_leftBumpOneShort_scaleK s psi q.1 q.2)
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)
  let H : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q =>
    Auto.aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 0) *
      Auto.aux_bf_realRescaled (s * q.1) (fun x => psi x) (q.2 1) * q.1⁻¹
  have hH : Integrable H (μ.prod volume) := by
    simpa [μ, H] using
      (integralFctKernelAtScale_triple_integrable psi s hs).re
  let e1 : RealVector 1 ≃ᵐ ℝ :=
    MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have he1 : MeasurePreserving e1 volume volume := by
    simpa [e1] using volume_preserving_piUnique (fun _ : Fin 1 => ℝ)
  have hpre : MeasurePreserving (fun w : RealVector 1 × ℝ => (e1 w.1, w.2))
      volume volume := by
    change MeasurePreserving (Prod.map e1 id) volume volume
    simpa only [Measure.volume_eq_prod] using
      he1.prod (MeasurePreserving.id (volume : Measure ℝ))
  have hshear : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
      volume volume := by
    change MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume)
    exact measurePreserving_add_prod (volume : Measure ℝ) (volume : Measure ℝ)
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he2 : MeasurePreserving e2 volume volume := by
    simpa [e2] using
      (PiLp.volume_preserving_toLp (Fin 2)).symm.trans
        (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have he2inv : MeasurePreserving e2.symm volume volume := he2.symm e2
  let e : RealVector 1 × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun w => e2.symm (e1 w.1 + w.2, w.2)
  have he : MeasurePreserving e volume volume := by
    have hcomp := he2inv.comp (hshear.comp hpre)
    convert hcomp using 1
    funext w
    rfl
  have heprod : MeasurePreserving (Prod.map id e) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod he
  have hcomp := heprod.integrable_comp_of_integrable hH
  refine hcomp.congr ?_
  filter_upwards [] with q
  dsimp [Function.comp_apply, H, e, e1, e2, aux_leftBumpOneShort_scaleK]
  simp
  ring
end Auto
