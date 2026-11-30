-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.fInv_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:01:17.793635+00:00
-- url     : https://prove2.me/submissions/30be05f5-1057-40b3-bfe9-f78f6831fdbe

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_51.hex_3b.Thm_PositivityTheory_KB_BlockInvariants_actL_sec
import Theorems.hex_0e.hex_be.Thm_PositivityTheory_KB_BlockInvariants_actL_inv_sec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem mat_actL_eq_conjTranspose_inv_mul_mul_inv (g : Gp L N) (h : HS L N) (w : InfinitePlace L) :
    mat (actL g h) w = ((g w : Matrix (Fin N) (Fin N) ℂ)⁻¹)ᴴ * mat h w * (g w : Matrix (Fin N) (Fin N) ℂ)⁻¹ := by
  simp [actL, actM, mat, mkHS]
  rfl
private theorem actL_mul' (a b : Gp L N) (x : HS L N) : actL (a * b) x = actL a (actL b x) := by
  refine HS_ext fun w => ?_
  rw [mat_actL_eq_conjTranspose_inv_mul_mul_inv, mat_actL_eq_conjTranspose_inv_mul_mul_inv, mat_actL_eq_conjTranspose_inv_mul_mul_inv, Pi.mul_apply, Units.val_mul, Matrix.mul_inv_rev,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
open ComplexOrder in
private theorem actL_mem_Pos (g : Gp L N) {h : HS L N} (hh : h ∈ Pos L N) : actL g h ∈ Pos L N := by
  simp only [Pos, Set.mem_setOf_eq] at hh ⊢
  intro w
  rw [mat_actL_eq_conjTranspose_inv_mul_mul_inv, ← Matrix.coe_units_inv]
  have hB : IsUnit (((g w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := Units.isUnit _
  have hBh : IsUnit (((g w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hB).star
  exact ((hh w).posSemidef.conjTranspose_mul_mul_same _).posDef_iff_isUnit.mpr
    ((hBh.mul (hh w).isUnit).mul hB)
end PositivityTheory.KB.BlockInvariants
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {q : ℕ} {β : HS L N [⋀^Fin q]→L[ℝ] ℝ} (hβ : UInv β) (g : Gp L N) : FInv (ext β) g := by
  intro h hh
  have hgh := actL_mem_Pos g hh
  have e1 : actL (sec (actL g h)) (actL g h) = (one L N).1 := actL_sec hgh
  have hu : actL (sec (actL g h) * g * (sec h)⁻¹) (one L N).1 = (one L N).1 := by
    rw [actL_mul', actL_mul', actL_inv_sec hh, e1]
  have hβu := hβ _ hu
  have hmul : sec (actL g h) * g = (sec (actL g h) * g * (sec h)⁻¹) * sec h := by group
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  calc β (fun i => actL (sec (actL g h)) (actL g (v i)))
      = β (fun i => actL (sec (actL g h) * g * (sec h)⁻¹) (actL (sec h) (v i))) := by
        congr 1
        funext i
        rw [← actL_mul', ← actL_mul', ← hmul]
    _ = β (fun i => actL (sec h) (v i)) := by
        have := congrArg (fun f => f (fun i => actL (sec h) (v i))) hβu
        simpa [Function.comp_def] using this
end PositivityTheory.KB.BlockInvariants
