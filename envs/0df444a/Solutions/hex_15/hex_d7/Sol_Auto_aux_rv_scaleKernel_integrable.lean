-- Prove2me | solution 1 for Auto.aux_rv_scaleKernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:18:27.179725+00:00
-- url     : https://prove2.me/submissions/031e79ec-3c2e-4e5b-9175-2a4015dd5a5c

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
public import Theorems.hex_f8.hex_69.Thm_Auto_aux_rv_unitIntervalKernel_integrable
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
theorem _root_.solution {t : ℝ} (ht : 0 < t) :
    Integrable (scaleKernel t unitIntervalKernel) volume := by
  have hcomp : Integrable (fun s : ℝ ↦ unitIntervalKernel (t⁻¹ * s)) volume :=
    aux_rv_unitIntervalKernel_integrable.comp_mul_left' (inv_ne_zero ht.ne')
  have hmul := hcomp.const_mul t⁻¹
  convert hmul using 1
  funext s
  simp only [scaleKernel]
end Auto
