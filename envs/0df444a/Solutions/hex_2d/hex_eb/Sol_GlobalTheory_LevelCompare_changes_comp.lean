-- Prove2me | solution 1 for GlobalTheory.LevelCompare.changes_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:08:14.332722+00:00
-- url     : https://prove2.me/submissions/f50b010c-d4db-4a3e-8b61-84026496d0aa

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_ee.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_RelativeGroupHatForm
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_91.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFormEqOne
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_d5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SimilitudesCorrespond
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_LevelCompare_level_pos
import Theorems.hex_b4.hex_43.Thm_GlobalTheory_LevelCompare_level_mem
import Theorems.hex_44.hex_2f.Thm_GlobalTheory_LevelCompare_exists_mid
import Theorems.hex_f1.hex_9a.Thm_GlobalTheory_LevelFibre_level_pos
import Theorems.hex_2d.hex_a3.Thm_GlobalTheory_ObjMaps_exists_sab_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (Xo : Moduli D l) {u u' : Lhat D ≃ₗ[Zhat] Lhat D}
    (hu : ∀ c x, u (hatMul D c x) = hatMul D c (u x)) {r r' : Xo.X ⟶ Xo.X} (h : ChangesLevelBy Xo u r)
    (h' : ChangesLevelBy Xo u' r') : ChangesLevelBy Xo (u * u') (r ≫ r') := by
  obtain ⟨m, h₁, h₂⟩ := h
  obtain ⟨m', h₁', h₂'⟩ := h'
  obtain ⟨n, hn⟩ := ObjMaps.exists_sab_comp m' m
  refine ⟨n, fun a b hab => ?_, fun a b hab => ?_⟩
  · obtain ⟨c, k₁, k₂⟩ := exists_mid hu (level_pos l) (level_mem l) hab
    rw [hn, ← Category.assoc, h₁ c b k₂, Category.assoc, h₁' a c k₁, Category.assoc]
  · obtain ⟨c, k₁, k₂⟩ := exists_mid hu l.A_pos (Ideal.mem_span_singleton_self _) hab
    rw [hn, ← Category.assoc, h₂ c b k₂, Category.assoc, h₂' a c k₁, Category.assoc]
end GlobalTheory.LevelCompare
