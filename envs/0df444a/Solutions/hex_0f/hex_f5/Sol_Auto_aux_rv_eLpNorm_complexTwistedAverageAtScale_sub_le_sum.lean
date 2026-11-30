-- Prove2me | solution 1 for Auto.aux_rv_eLpNorm_complexTwistedAverageAtScale_sub_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:18:12.00462+00:00
-- url     : https://prove2.me/submissions/dd19893c-9e3e-419b-8486-9bd59f623d5e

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
public import Theorems.hex_bc.hex_a8.Thm_Auto_aux_rv_norm_complexComponentPhase
public import Theorems.hex_c8.hex_21.Thm_Auto_aux_rv_complexTwistedAverageAtScale_sub_expand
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
theorem _root_.solution {n : ℕ}
    (a b : ℝ) (χ : ℝ → ℝ) (f : Fin n → rteRealVector n → ℂ)
    (hint : ∀ ε : Fin n → Fin 2, ∀ x : rteRealVector n, ∀ r : Fin 2,
      Integrable (fun s : ℝ ↦
        (scaleKernel (if r = 0 then a else b) χ s : ℂ) * ∏ i,
          (complexComponent ε f i (x + s • coordinateAxis i) : ℂ)))
    (hmem : ∀ ε : Fin n → Fin 2,
      MemLp (fun x ↦ Auto.rteTwistedAverageAtScale a χ
          (complexComponent ε f) x -
        Auto.rteTwistedAverageAtScale b χ (complexComponent ε f) x) 2 volume) :
    eLpNorm (fun x ↦ complexTwistedAverageAtScale a χ f x -
      complexTwistedAverageAtScale b χ f x) 2 volume ≤
      ∑ ε : Fin n → Fin 2, eLpNorm
        (fun x ↦ Auto.rteTwistedAverageAtScale a χ
            (complexComponent ε f) x -
          Auto.rteTwistedAverageAtScale b χ
            (complexComponent ε f) x) 2 volume := by
  let g : (Fin n → Fin 2) → rteRealVector n → ℂ := fun ε ↦
    aux_rv_complexComponentPhase ε • fun x ↦
      ((Auto.rteTwistedAverageAtScale a χ (complexComponent ε f) x -
        Auto.rteTwistedAverageAtScale b χ (complexComponent ε f) x : ℝ) : ℂ)
  have hsum : eLpNorm (∑ ε, g ε) 2 volume ≤ ∑ ε, eLpNorm (g ε) 2 volume := by
    refine eLpNorm_sum_le ?_ (by norm_num)
    intro ε _
    have hcast : MemLp (fun x ↦
        ((Auto.rteTwistedAverageAtScale a χ (complexComponent ε f) x -
          Auto.rteTwistedAverageAtScale b χ
            (complexComponent ε f) x : ℝ) : ℂ)) 2 volume := by
      simpa using (hmem ε).continuousLinearMap_comp Complex.ofRealCLM
    dsimp [g]
    exact (hcast.const_smul (aux_rv_complexComponentPhase ε)).aestronglyMeasurable
  calc
    eLpNorm (fun x ↦ complexTwistedAverageAtScale a χ f x -
        complexTwistedAverageAtScale b χ f x) 2 volume =
        eLpNorm (∑ ε, g ε) 2 volume := by
      apply eLpNorm_congr_ae
      filter_upwards [] with x
      simpa [g, smul_eq_mul] using
        aux_rv_complexTwistedAverageAtScale_sub_expand a b χ f x
          (fun ε ↦ hint ε x 0) (fun ε ↦ hint ε x 1)
    _ ≤ ∑ ε, eLpNorm (g ε) 2 volume := hsum
    _ = ∑ ε : Fin n → Fin 2, eLpNorm
        (fun x ↦ Auto.rteTwistedAverageAtScale a χ
            (complexComponent ε f) x -
          Auto.rteTwistedAverageAtScale b χ
            (complexComponent ε f) x) 2 volume := by
      apply Finset.sum_congr rfl
      intro ε _
      dsimp [g]
      rw [eLpNorm_const_smul]
      have hphase : ‖aux_rv_complexComponentPhase ε‖ₑ = 1 := by
        have hnn : ‖aux_rv_complexComponentPhase ε‖₊ = 1 :=
          NNReal.eq (aux_rv_norm_complexComponentPhase ε)
        simpa [enorm_eq_nnnorm] using
          congrArg (fun r : NNReal ↦ (r : ENNReal)) hnn
      rw [hphase, one_mul]
      apply eLpNorm_congr_norm_ae
      filter_upwards [] with x
      exact Complex.norm_real _
end Auto
