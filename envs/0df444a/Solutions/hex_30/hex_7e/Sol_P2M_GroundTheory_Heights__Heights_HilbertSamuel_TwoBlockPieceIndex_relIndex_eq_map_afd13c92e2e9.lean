-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_relIndex_eq_map_afd13c92e2e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:15.523818+00:00
-- url     : https://prove2.me/submissions/614c3b45-cf0c-4ed0-ae6e-977bdde4328f

import Mathlib
import Definitions.hex_1c.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceIndex
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_95.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
theorem _root_.solution {M : Type*} [AddCommGroup M] (f : M →ₗ[ℤ] Ω) {A B H : Submodule ℤ M} (hA : A ≤ H)
    (hB : B ≤ H) (hker : ∀ u ∈ H, f u = 0 → u ∈ A) :
    A.toAddSubgroup.relIndex B.toAddSubgroup = (A.map f).toAddSubgroup.relIndex (B.map f).toAddSubgroup := by
  have hAB : A.toAddSubgroup ⊓ B.toAddSubgroup =
      (A.map f).toAddSubgroup.comap f.toAddMonoidHom ⊓ B.toAddSubgroup := by
    ext u
    simp only [AddSubgroup.mem_inf, Submodule.mem_toAddSubgroup, AddSubgroup.mem_comap,
      LinearMap.toAddMonoidHom_coe, Submodule.mem_map]
    constructor
    · rintro ⟨huA, huB⟩
      exact ⟨⟨u, huA, rfl⟩, huB⟩
    · rintro ⟨⟨v, hvA, hv⟩, huB⟩
      refine ⟨?_, huB⟩
      have : u - v ∈ A := hker _ (sub_mem (hB huB) (hA hvA)) (by rw [map_sub, hv, sub_self])
      simpa using add_mem this hvA
  rw [← AddSubgroup.inf_relIndex_right, hAB, AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_comap]
  congr 1
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
