-- Prove2me | solution 1 for UnitaryProducts.PaperProof.qaoa_smooth_unitary_family
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:56.995133+00:00
-- url     : https://prove2.me/submissions/28134d2a-0423-4524-9c61-67250b2bf8b7

module
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_5f.hex_d7.Def_UnitaryProducts_PaperProof_ExamplesProse
public import Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul
public import Theorems.hex_f3.hex_a1.Thm_UnitaryProducts_contDiffAt_evol_one
public import Theorems.hex_3f.hex_2a.Thm_UnitaryProducts_evol_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (B C : 𝕄) (hB : B.IsHermitian) (hC : C.IsHermitian)
    (β γ : ℝ → ℝ) (hβ : ContDiffOn ℝ 2 β (Icc (0 : ℝ) 1))
    (hγ : ContDiffOn ℝ 2 γ (Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 (fun s ↦ evol ((β s) • B) 1 * evol ((γ s) • C) 1)
      (Icc (0 : ℝ) 1) ∧
    ∀ s : ℝ, evol ((β s) • B) 1 * evol ((γ s) • C) 1 ∈ unitary 𝕄 := by
  have hcB : ContDiffOn ℝ 2 (fun s ↦ (β s) • B) (Icc (0 : ℝ) 1) :=
    hβ.smul contDiffOn_const
  have hcC : ContDiffOn ℝ 2 (fun s ↦ (γ s) • C) (Icc (0 : ℝ) 1) :=
    hγ.smul contDiffOn_const
  have hleft : ContDiffOn ℝ 2 (fun s ↦ evol ((β s) • B) 1) (Icc (0 : ℝ) 1) := by
    intro s hs
    have he := (contDiffAt_evol_one ((β s) • B) (n := 2)).restrict_scalars ℝ
    have h := he.comp_contDiffWithinAt s (hcB s hs)
    exact h
  have hright : ContDiffOn ℝ 2 (fun s ↦ evol ((γ s) • C) 1) (Icc (0 : ℝ) 1) := by
    intro s hs
    have he := (contDiffAt_evol_one ((γ s) • C) (n := 2)).restrict_scalars ℝ
    have h := he.comp_contDiffWithinAt s (hcC s hs)
    exact h
  refine ⟨hleft.mul hright, fun s ↦ ?_⟩
  exact mul_mem (evol_mem_unitary (Separation.isHermitian_real_smul hB _) 1)
    (evol_mem_unitary (Separation.isHermitian_real_smul hC _) 1)
end UnitaryProducts.PaperProof
