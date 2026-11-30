-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.actL_inv_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:40.856945+00:00
-- url     : https://prove2.me/submissions/e1f5715d-d78d-4481-86f8-d0588d576227

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_51.hex_3b.Thm_PositivityTheory_KB_BlockInvariants_actL_sec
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
private theorem gl_coe_inv_mul_coe_eq_one (B : GL (Fin N) ℂ) :
    (B : Matrix (Fin N) (Fin N) ℂ)⁻¹ * (B : Matrix (Fin N) (Fin N) ℂ) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp B.isUnit)
private theorem actL_inv_actL' (g : Gp L N) (h : HS L N) : actL g⁻¹ (actL g h) = h := by
  refine HS_ext fun w => ?_
  rw [mat_actL_eq_conjTranspose_inv_mul_mul_inv, mat_actL_eq_conjTranspose_inv_mul_mul_inv]
  have e : ((g⁻¹ w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)⁻¹ = (g w : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Pi.inv_apply, Matrix.coe_units_inv, Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (g w).isUnit)]
  rw [e]
  calc _ = ((g w : Matrix (Fin N) (Fin N) ℂ)⁻¹ * (g w : Matrix (Fin N) (Fin N) ℂ))ᴴ * mat h w *
        ((g w : Matrix (Fin N) (Fin N) ℂ)⁻¹ * (g w : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = mat h w := by rw [gl_coe_inv_mul_coe_eq_one]; simp
end PositivityTheory.KB.BlockInvariants
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {h : HS L N} (hh : h ∈ Pos L N) : actL (sec h)⁻¹ (one L N).1 = h := by
  rw [← actL_sec hh, actL_inv_actL']
end PositivityTheory.KB.BlockInvariants
