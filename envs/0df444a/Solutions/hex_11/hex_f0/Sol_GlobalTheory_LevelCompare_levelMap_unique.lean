-- Prove2me | solution 1 for GlobalTheory.LevelCompare.levelMap_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:34:20.716944+00:00
-- url     : https://prove2.me/submissions/f293fa5c-86b6-441c-9078-2e5db095672a

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_86.hex_8c.Thm_GlobalTheory_LevelCompare_Matches_unique
import Theorems.hex_98.hex_61.Thm_GlobalTheory_LevelCompare_IsSimil_unique
import Theorems.hex_99.hex_5b.Thm_GlobalTheory_LevelCompare_isReduced
import Theorems.hex_18.hex_0d.Thm_GlobalTheory_LevelCompare_spMap_id
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_ObjMaps_exists_sab_cancel
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp
import Theorems.hex_26.hex_f2.Thm_GlobalTheory_obj_pull
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.RelativeGroupHatForm
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
variable {l l₂ : Level H}
namespace GlobalTheory.LevelCompare
theorem _root_.solution (h : l.Dvd l₂) (Xo : Moduli D l) (Xo₂ : Moduli D l₂) {π π' : Xo₂.X ⟶ Xo.X}
    (hπ : IsOver h Xo Xo₂ π) (hπ' : IsOver h Xo Xo₂ π') (k : PullsBack Xo Xo₂ π) (k' : PullsBack Xo Xo₂ π') :
    π' = π := by
  obtain ⟨m, h₁, h₂⟩ := k
  obtain ⟨m', h₁', h₂'⟩ := k'
  obtain ⟨o, ⟨n⟩⟩ := obj_pull E H D l _ _ (baseKA l) (baseKA l) (RingHom.id _) _ _ Xo.s (π ≫ Xo.s) (𝟙 _ ≫ π)
    rfl rfl (by rw [spMap_id, Category.id_comp, Category.comp_id]) Xo.univ
  obtain ⟨i, hi⟩ := ObjMaps.exists_sab_cancel m n.toSABMap
  obtain ⟨n', hn'⟩ := ObjMaps.exists_sab_comp m' i
  have key : ∀ (x : 𝟙_ (Over Xo₂.X) ⟶ o.t.G) (y : 𝟙_ (Over Xo₂.X) ⟶ Xo₂.univ.t.G),
      x.left ≫ n.toSABMap.φ = y.left ≫ m.φ → x.left ≫ n'.φ = y.left ≫ m'.φ := fun x y e => by
    have : x.left ≫ i.φ = y.left := m.cart.1.hom_ext (by rw [Category.assoc, ← e, hi]) (by
      rw [Category.assoc, i.cart.1.w, Category.comp_id, Over.w, Over.w])
    rw [hn', ← this, Category.assoc]
  have := (Xo.rep Xo₂.X _ (isReduced Xo₂) o).unique
    (y₁ := 𝟙 _ ≫ π') (y₂ := 𝟙 _ ≫ π) ⟨by rw [Category.id_comp, hπ', ← hπ], ⟨⟨n', fun a => ?_, fun a => ?_⟩⟩⟩
    ⟨by rw [Category.id_comp], ⟨n⟩⟩
  · simpa using this
  · exact (key _ _ (by rw [h₁, n.eta, Category.id_comp])).trans ((h₁' a).trans (by rw [Category.id_comp]))
  · exact (key _ _ (by rw [h₂, n.etaA, Category.id_comp])).trans ((h₂' a).trans (by rw [Category.id_comp]))
end GlobalTheory.LevelCompare
