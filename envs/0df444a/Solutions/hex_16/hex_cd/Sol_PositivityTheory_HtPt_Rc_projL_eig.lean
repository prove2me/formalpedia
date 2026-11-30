-- Prove2me | solution 1 for PositivityTheory.HtPt.Rc.projL_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:55:44.901902+00:00
-- url     : https://prove2.me/submissions/a944c6a2-1eff-4f05-b7f0-05083b27fe3d

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Definitions.hex_d4.hex_09.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RcProj
import Theorems.hex_e5.hex_1d.Thm_PositivityTheory_HtPt_Rc_projL_apply
import Theorems.hex_45.hex_02.Thm_PositivityTheory_HtPt_Rc_projL_mem
import Theorems.hex_cd.hex_7e.Thm_PositivityTheory_HtPt_Rc_mul_inv_unit
import Theorems.hex_0b.hex_ed.Thm_ReciprocityTheory_PGsh_Up_mem_aug


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {F : Type} [Field F]
  [Fintype F] [DecidableEq F]
variable {N X : Type} [AddCommGroup N] [Module F N] [AddCommGroup X] [Module F X]
namespace PositivityTheory.HtPt.Rc
theorem _root_.solution (hu : ∃ u : R, algebraMap R C u = (Fintype.card Fˣ : C)⁻¹) (χ : MulChar F R)
    {M : Submodule R (N → C)} (hM : FStable F M) {g : N → C} (hg : g ∈ augIdeal M) :
    projL χ g ∈ eig M χ := by
  rw [mem_aug] at hg
  refine ⟨projL_mem hu χ M hM hg.1, fun a x => ?_⟩
  by_cases ha : a = 0
  · rw [ha, zero_smul, MulChar.map_zero, map_zero, zero_mul, projL_apply]
    simp only [smul_zero, hg.2, mul_zero, Finset.sum_const_zero]
  · obtain ⟨a, rfl⟩ := (isUnit_iff_ne_zero.2 ha)
    rw [projL_apply, projL_apply, mul_left_comm, Finset.mul_sum Finset.univ _ (algebraMap R C _),
      ← Equiv.sum_comp (Equiv.mulRight a) (fun b : Fˣ => algebraMap R C (χ (a : F)) *
        (algebraMap R C (χ⁻¹ (b : F)) * g ((b : F) • x)))]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Equiv.coe_mulRight, Units.val_mul, mul_smul, ← mul_assoc, ← map_mul, map_mul χ⁻¹,
      mul_left_comm, mul_inv_unit, mul_one]
end PositivityTheory.HtPt.Rc
