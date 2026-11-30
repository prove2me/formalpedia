-- Prove2me | solution 1 for Auto.aux_prism_one_integrand_eq_rankOneRaw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:18:43.292768+00:00
-- url     : https://prove2.me/submissions/4be2e3ca-eb21-465f-95c4-867b433c0127

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_0e.hex_53.Thm_Auto_aux_coordinateSum_finOne
public import Theorems.hex_8f.hex_f6.Thm_Auto_aux_prod_cubeCorners_snoc_two


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (phi : ℝ → ℝ)
    (F : Fin n → SchwartzMap (RealVector n) ℝ)
    (K : KKernel 1)
    (hK : ∀ u : RealVector 1 × ℝ,
      K u = c * phi (u.1 0 + u.2) * phi u.2)
    (p : (RealVector 1 × RealVector 1) × RealVector (n - 1 + 1)) :
    K (p.1.2 - p.1.1, coordinateSum p.1.1 + coordinateSum p.2) *
      ∏ h : Fin 1 → Fin 2, ∏ i : Fin (n - 1 + 1),
        F (prismIndex (n := n) (k := 1) (by omega) hn i)
          (prismPoint (n := n) (k := 1) (by omega) hn p.1 p.2 h i) =
      aux_rankOneRawIntegrand n hn c phi F p := by
  rw [hK]
  have hsum0 : coordinateSum p.1.1 = p.1.1 0 := aux_coordinateSum_finOne p.1.1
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
  have hprod :
      (∏ h : Fin 1 → Fin 2, ∏ i : Fin (n - 1 + 1),
        F (prismIndex (n := n) (k := 1) (by omega) hn i)
          (prismPoint (n := n) (k := 1) (by omega) hn p.1 p.2 h i)) =
      (∏ i : Fin (n - 1 + 1),
        F (prismIndex (n := n) (k := 1) (by omega) hn i)
          (concatVector n 1 hn (fun _ : Fin 1 => p.1.1 0) (eraseVector i p.2))) *
      (∏ i : Fin (n - 1 + 1),
        F (prismIndex (n := n) (k := 1) (by omega) hn i)
          (concatVector n 1 hn (fun _ : Fin 1 => p.1.2 0) (eraseVector i p.2))) := by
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
  rw [hsum0, hprod]
  simp only [aux_rankOneRawIntegrand, aux_rankOneFactor]
  have hdiff : (p.1.2 - p.1.1 : RealVector 1) 0 = p.1.2 0 - p.1.1 0 := by rfl
  rw [hdiff]
  ring_nf
end Auto
