-- Prove2me | solution 1 for Auto.aux_formPos_prism_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:16.514173+00:00
-- url     : https://prove2.me/submissions/a5181987-80cd-4488-b7e7-af4f5ac3937c

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_8f.hex_f6.Thm_Auto_aux_prod_cubeCorners_snoc_two


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) :
    (∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
      F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
        (prismPoint (n := d + 1) (k := 1) (by omega) (by omega) p.1 p.2 h i)) =
      (∏ i : Fin (d + 1),
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
          (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => p.1.1 0)
            (eraseVector i p.2))) *
      (∏ i : Fin (d + 1),
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
          (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => p.1.2 0)
            (eraseVector i p.2))) := by
  have hcorner0 : cubeCorner p.1 (Fin.snoc (default : Fin 0 → Fin 2) (0 : Fin 2)) =
      (fun _ : Fin 1 => p.1.1 0) := by
    funext j
    fin_cases j
    simp [Fin.snoc_zero, cubeCorner]
  have hcorner1 : cubeCorner p.1 (Fin.snoc (default : Fin 0 → Fin 2) (1 : Fin 2)) =
      (fun _ : Fin 1 => p.1.2 0) := by
    funext j
    fin_cases j
    simp [Fin.snoc_zero, cubeCorner]
  rw [aux_prod_cubeCorners_snoc_two]
  simp only [Fintype.prod_unique]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [prismPoint]
    congr 2
  · apply Finset.prod_congr rfl
    intro i _
    rw [prismPoint]
    congr 2
end Auto
