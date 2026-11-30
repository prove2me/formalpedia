-- Prove2me | Definitions.hex_b4.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCycleExpand
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCycleExpand
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:42:27.652661+00:00
-- url     : https://prove2.me/theorems/b4bde999-fd52-4bc6-9aff-f8ef84e7d6b6
-- title:
--   PTwo Block Cycle Expand
-- statement:
--   Definitions and structural lemmas for PTwo Block Cycle Expand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockCycleExpand.lean

import Mathlib
import Definitions.hex_2b.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCycleExpand
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_b8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMixedNumberPolynomial
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace TwoBlockCycleExpand
theorem geoNum_update_last_add {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (W : Ideal (MRing ι))
    {n : ℕ} (v : Fin (n + 1) → K → ℤ) (x y : K → ℤ) :
    geoNum (n + 1) W (Function.update v (Fin.last n) (x + y)) =
      geoNum (n + 1) W (Function.update v (Fin.last n) x) + geoNum (n + 1) W (Function.update v (Fin.last n) y) := by
  simp only [geoNum, Fin.init_update_last, Function.update_self]
  split_ifs
  · simp [add_mul, Finset.sum_add_distrib]
  · simp
theorem geoNum_update_last_smul {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (W : Ideal (MRing ι))
    {n : ℕ} (v : Fin (n + 1) → K → ℤ) (c : ℤ) (x : K → ℤ) :
    geoNum (n + 1) W (Function.update v (Fin.last n) (c • x)) =
      c * geoNum (n + 1) W (Function.update v (Fin.last n) x) := by
  simp only [geoNum, Fin.init_update_last, Function.update_self]
  split_ifs
  · simp [mul_assoc, Finset.mul_sum]
  · simp
theorem geoNum_update_eq_last {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (W : Ideal (MRing ι))
    {n : ℕ} (hsym : ∀ (v : Fin (n + 1) → K → ℤ) (σ : Equiv.Perm (Fin (n + 1))), geoNum (n + 1) W (v ∘ σ) = geoNum (n + 1) W v)
    (v : Fin (n + 1) → K → ℤ) (j : Fin (n + 1)) (z : K → ℤ) :
    geoNum (n + 1) W (Function.update v j z) =
      geoNum (n + 1) W (Function.update (v ∘ Equiv.swap j (Fin.last n)) (Fin.last n) z) := by
  rw [← hsym (Function.update v j z) (Equiv.swap j (Fin.last n)), Function.update_comp_equiv,
    Equiv.symm_swap, Equiv.swap_apply_left]
def geoNumMulti {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (W : Ideal (MRing ι)) (D : ℕ)
    (hsym : ∀ (v : Fin D → K → ℤ) (σ : Equiv.Perm (Fin D)), geoNum D W (v ∘ σ) = geoNum D W v) :
    MultilinearMap ℤ (fun _ : Fin D => K → ℤ) ℤ where
  toFun := geoNum D W
  map_update_add' := by
    intro inst v j x y
    cases D with
    | zero => exact j.elim0
    | succ n =>
      obtain rfl : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
      exact (show geoNum (n + 1) W (Function.update v j (x + y)) =
          geoNum (n + 1) W (Function.update v j x) + geoNum (n + 1) W (Function.update v j y) by
        rw [geoNum_update_eq_last W hsym v j (x + y), geoNum_update_eq_last W hsym v j x,
          geoNum_update_eq_last W hsym v j y, geoNum_update_last_add])
  map_update_smul' := by
    intro inst v j c x
    cases D with
    | zero => exact j.elim0
    | succ n =>
      obtain rfl : inst = instDecidableEqFin (n + 1) := Subsingleton.elim _ _
      exact (show geoNum (n + 1) W (Function.update v j (c • x)) = c • geoNum (n + 1) W (Function.update v j x) by
        rw [geoNum_update_eq_last W hsym v j (c • x), geoNum_update_eq_last W hsym v j x,
          geoNum_update_last_smul, smul_eq_mul])
variable {κ : Type} [Fintype κ]
end TwoBlockCycleExpand
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


