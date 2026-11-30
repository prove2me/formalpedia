-- Prove2me | solution 1 for PositivityTheory.PrwZar.QiP.comp_powPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:05:00.102974+00:00
-- url     : https://prove2.me/submissions/096f0177-66af-4646-8ae5-6e1018e21ac4

import Mathlib
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasChartsOfForallIsAffineOpen
import Definitions.hex_be.hex_9d.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_QiPtsA
import Theorems.hex_8e.hex_2b.Thm_PositivityTheory_PrwZar_QiP_spMap_comp
import Theorems.hex_54.hex_0f.Thm_PositivityTheory_PrwZar_QiP_pt_ext
import Theorems.hex_a9.hex_12.Thm_PositivityTheory_PrwZar_QiP_powPt_spec
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open GlobalTheory.CompanionTheory.Ar.GR
open PositivityTheory PositivityTheory.PrwZar PositivityTheory.PrwZar.QiP
variable {R : Type} [CommRing R] {F : Type} [CommRing F] [Algebra R F]
variable {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {h : sp (R₀ := R) F ⟶ G}
variable {S T : Type} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
namespace PositivityTheory.PrwZar.QiP
theorem _root_.solution (hs : IsFinFlatSub G F h) (ψ : S →ₐ[R] T) (φ : F →ₐ[R] S) (n : ℕ) :
    ψ.comp (powPt hs φ n) = powPt hs (ψ.comp φ) n := by
  apply pt_ext hs
  rw [powPt_spec, ← spMap_comp, Category.assoc, powPt_spec, MonObj.comp_pow, ← Category.assoc, spMap_comp]
end PositivityTheory.PrwZar.QiP
