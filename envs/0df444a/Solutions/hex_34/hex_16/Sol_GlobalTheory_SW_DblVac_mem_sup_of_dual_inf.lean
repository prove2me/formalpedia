-- Prove2me | solution 1 for GlobalTheory.SW.DblVac.mem_sup_of_dual_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:25:19.614482+00:00
-- url     : https://prove2.me/submissions/d2b820fa-bc40-4e6d-a50c-ea1a616302c5

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_e0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RelIndexDualSubmoduleInfOfSelfDual
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Theorems.hex_0c.hex_ee.Thm_GlobalTheory_DualFamily_span_eq_top
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_71.hex_36.Thm_GlobalTheory_eq_zero_of_forall_rat_smul_mem
import Theorems.hex_56.hex_e1.Thm_GlobalTheory_exists_basis_span_eq_of_isLattice
import Theorems.hex_9b.hex_e2.Thm_GlobalTheory_isLattice_of_fg_dualSubmodule
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblVac
namespace GlobalTheory.SW.DblVac
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (B : LinearMap.BilinForm ℚ V) (hB : ∀ x y, B x y = -B y x) {A₁ A₂ : AddSubgroup V}
    (f₁ : A₁.FG) (f₂ : A₂.FG) (h₁ : ∀ y, y ∈ A₁ ↔ ∀ y' ∈ A₁, ∃ k : ℤ, B y y' = k)
    (h₂ : ∀ y, y ∈ A₂ ↔ ∀ y' ∈ A₂, ∃ k : ℤ, B y y' = k) {x : V}
    (hx : ∀ y ∈ A₁, y ∈ A₂ → ∃ k : ℤ, B y x = k) : x ∈ A₁ ⊔ A₂ := by
  set N₁ : Submodule ℤ V := A₁.toIntSubmodule with hN₁
  set N₂ : Submodule ℤ V := A₂.toIntSubmodule with hN₂
  have hmem1 : ∀ q : ℚ, q ∈ (1 : Submodule ℤ ℚ) ↔ ∃ k : ℤ, q = k := by
    intro q
    rw [Submodule.mem_one]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp⟩
  have g₁ : N₁.FG := by
    rw [Submodule.fg_iff_addSubgroup_fg, hN₁, AddSubgroup.toIntSubmodule_toAddSubgroup]
    exact f₁
  have g₂ : N₂.FG := by
    rw [Submodule.fg_iff_addSubgroup_fg, hN₂, AddSubgroup.toIntSubmodule_toAddSubgroup]
    exact f₂
  have sd₁ : B.dualSubmodule N₁ = N₁ := by
    ext y
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    change (∀ y' ∈ A₁, B y y' ∈ (1 : Submodule ℤ ℚ)) ↔ y ∈ A₁
    simp only [hmem1]
    exact (h₁ y).symm
  have sd₂ : B.dualSubmodule N₂ = N₂ := by
    ext y
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    change (∀ y' ∈ A₂, B y y' ∈ (1 : Submodule ℤ ℚ)) ↔ y ∈ A₂
    simp only [hmem1]
    exact (h₂ y).symm

  have hsepL : ∀ m : V, (∀ n, B m n = 0) → m = 0 := by
    intro m hm
    apply GlobalTheory.eq_zero_of_forall_rat_smul_mem N₁ g₁
    intro q
    change q • m ∈ A₁
    rw [h₁]
    intro y' _
    exact ⟨0, by simp [hm]⟩
  have hnd : B.Nondegenerate := by
    refine ⟨hsepL, fun n hn => hsepL n fun m => ?_⟩
    rw [hB, hn m, neg_zero]
  have lat₁ : N₁.IsLattice ℚ :=
    GlobalTheory.isLattice_of_fg_dualSubmodule B hnd N₁ g₁ (by rw [sd₁]; exact g₁)
  have hsup : (N₁ ⊔ N₂).IsLattice ℚ := by
    refine ⟨g₁.sup g₂, ?_⟩
    rw [eq_top_iff, ← lat₁.span_eq_top]
    exact Submodule.span_mono (fun z hz => Submodule.mem_sup_left hz)
  obtain ⟨b, hb⟩ := GlobalTheory.exists_basis_span_eq_of_isLattice (N₁ ⊔ N₂)

  have hdual : B.dualSubmodule (N₁ ⊔ N₂) = N₁ ⊓ N₂ := by
    ext y
    rw [Submodule.mem_inf]
    constructor
    · intro hy
      have d₁ : y ∈ B.dualSubmodule N₁ := fun z hz => hy z (Submodule.mem_sup_left hz)
      have d₂ : y ∈ B.dualSubmodule N₂ := fun z hz => hy z (Submodule.mem_sup_right hz)
      rw [sd₁] at d₁
      rw [sd₂] at d₂
      exact ⟨d₁, d₂⟩
    · rintro ⟨hy₁, hy₂⟩ z hz
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      rw [← sd₁] at hy₁
      rw [← sd₂] at hy₂
      rw [map_add]
      exact add_mem (hy₁ z₁ hz₁) (hy₂ z₂ hz₂)
  have hx' : x ∈ B.flip.dualSubmodule (B.dualSubmodule (N₁ ⊔ N₂)) := by
    rw [hdual]
    intro y hy
    change B y x ∈ (1 : Submodule ℤ ℚ)
    rw [hmem1]
    exact hx y (Submodule.mem_inf.mp hy).1 (Submodule.mem_inf.mp hy).2
  rw [hb, LinearMap.BilinForm.dualSubmodule_flip_dualSubmodule_of_basis B hnd b, ← hb] at hx'
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hx'
  exact AddSubgroup.add_mem_sup hz₁ hz₂
end GlobalTheory.SW.DblVac
