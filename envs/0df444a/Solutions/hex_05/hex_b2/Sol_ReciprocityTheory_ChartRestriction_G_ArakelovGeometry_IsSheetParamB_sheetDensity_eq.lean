-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.IsSheetParamB.sheetDensity_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:50:12.354761+00:00
-- url     : https://prove2.me/submissions/d836b87a-d610-47c1-a018-bad222c0e7b7

import Definitions.hex_01.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AParamSt
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a1.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStBA
import Theorems.hex_b8.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsSheetParamB_isSheet
import Theorems.hex_d2.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsSheetParamB_eventuallyEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.GeometryOfNumbersTheory MvPolynomial MeasureTheory Module Filter Topology
open scoped ComplexOrder
variable {κ : Type} [Fintype κ] {D : ℕ}
variable {P : Ideal (MRing (GlobalTheory κ))} {Ψ : (((k : Unit) → GlobalTheory κ k) → ℂ) →ₗ[ℂ] (Fin (D + 1) → ℂ)}
  {U : Set (Fin D → ℂ)} {γ : (Fin D → ℂ) → Ix κ → ℂ}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace IsSheetParamB
theorem _root_.solution (hs : IsSheetParamB P Ψ U γ) {y : Fin D → ℂ} (hy : y ∈ U)
    (φ : Fin D → (Ix κ → ℂ) → ℝ) (h : (Ix κ → ℂ) → ℝ) :
    sheetDensity P Ψ φ h y (segre (ι := GlobalTheory κ) (γ y)) =
      h (γ y) * maDensity (fun j y' => φ j (γ y')) y := by
  have hex : ∃ γ'', IsSheet P Ψ y (segre (ι := GlobalTheory κ) (γ y)) γ'' := ⟨γ, hs.isSheet hy⟩
  simp only [sheetDensity, dif_pos hex]
  have heq := hs.eventuallyEq hy hex.choose_spec
  have hpt : hex.choose y = γ y := heq.self_of_nhds
  rw [hpt]
  congr 1
  unfold maDensity
  congr 4
  funext k
  unfold cxHessian
  have hf : (fun y' => φ k (hex.choose y')) =ᶠ[𝓝 y] fun y' => φ k (γ y') :=
    heq.fun_comp (φ k)
  rw [hf.fderiv.fderiv_eq]
end IsSheetParamB
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
