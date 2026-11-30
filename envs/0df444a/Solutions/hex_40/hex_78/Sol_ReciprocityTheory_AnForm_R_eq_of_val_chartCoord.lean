-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.eq_of_val_chartCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:00:45.001582+00:00
-- url     : https://prove2.me/submissions/d8d34649-4625-4431-b341-4851f1a7d569

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Theorems.hex_c9.hex_60.Thm_ReciprocityTheory_AnForm_R_mem_basicOpen_iff_val_ne
import Theorems.hex_9d.hex_81.Thm_ReciprocityTheory_AnForm_R_val_chart_eq_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (p : (k : K) → ι k) (y y' : projX P hP) (hy : y ∈ (chartOpen hP p).1)
    (hy' : y' ∈ (chartOpen hP p).1) (hc : IsClosed ({y} : Set (projX P hP)))
    (hc' : IsClosed ({y'} : Set (projX P hP)))
    (h : ∀ q, val (toSpecC hP) (chartCoord hP p q) y hy = val (toSpecC hP) (chartCoord hP p q) y' hy') :
    y = y' := by
  by_contra hne
  have hU : IsAffineOpen (chartOpen hP p).1 := (chartOpen hP p).2
  let V : (projX P hP).Opens := ⟨({y'} : Set (projX P hP))ᶜ, hc'.isOpen_compl⟩
  have hyV : y ∈ V := by
    show y ∉ ({y'} : Set (projX P hP))
    exact fun h' => hne h'
  obtain ⟨a, haV, hya⟩ := hU.exists_basicOpen_le (⟨y, hyV⟩ : V) hy
  have hy'a : y' ∉ (projX P hP).basicOpen a := fun h' => haV h' (Set.mem_singleton y')
  obtain ⟨f, hf⟩ := val_chart_eq_eval p a
  rw [mem_basicOpen_iff_val_ne (toSpecC hP) a y hy hc, hf y hy hc] at hya
  rw [mem_basicOpen_iff_val_ne (toSpecC hP) a y' hy' hc', hf y' hy' hc'] at hy'a
  have he : (fun q => val (toSpecC hP) (chartCoord hP p q) y' hy') =
      fun q => val (toSpecC hP) (chartCoord hP p q) y hy := funext fun q => (h q).symm
  rw [he] at hy'a
  exact hy'a hya
end ReciprocityTheory.AnForm.R
