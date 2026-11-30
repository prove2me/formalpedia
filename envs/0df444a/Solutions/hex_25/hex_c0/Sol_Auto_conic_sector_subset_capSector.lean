-- Prove2me | solution 1 for Auto.conic_sector_subset_capSector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:08:21.288132+00:00
-- url     : https://prove2.me/submissions/61d135ff-dc04-4a1a-9ea0-87f8a90dce5f

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.psiScaled_apply
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
open FourierTransform SchwartzMap LineDeriv
namespace Auto
theorem _root_.solution {N : ℕ} (j : Fin N) :
    Superorthogonal.CDW.conic_sector j ⊆
      capSector (1 / (N : ℝ))
        (capInterval (1 / (N : ℝ)) (((j : ℝ) + 1 / 2) * (1 / (N : ℝ)))) := by
  rintro ξ ⟨r, t, u, hr, ht, hu, h0, h1, h2⟩
  refine ⟨r, t, u, hr.1, hr.2, ?_, ?_, ?_⟩
  · change t ∈ Set.Icc _ _
    have hleft : ((j : ℝ) + 1 / 2) * (1 / (N : ℝ)) - (1 / (N : ℝ)) / 2 =
        (j : ℝ) / N := by ring
    have hright : ((j : ℝ) + 1 / 2) * (1 / (N : ℝ)) + (1 / (N : ℝ)) / 2 =
        ((j : ℝ) + 1) / N := by ring
    rwa [hleft, hright]
  · convert hu using 1
    norm_num [zpow_neg, one_div, inv_pow]

  · ext i
    fin_cases i <;> simp [Phi, h0, h1, h2]
end Auto
