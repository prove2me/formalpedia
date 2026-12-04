-- Prove2me | solution 1 for GlobalTheory.Vanishing.vanishesTo_pullChart_iff_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:14:34.456983+00:00
-- url     : https://prove2.me/submissions/b0412e65-4460-411f-bc2b-713942242df4

import Mathlib
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Theorems.hex_45.hex_48.Thm_GlobalTheory_Vanishing_comap_map_stalkMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_da.hex_53.Thm_GlobalTheory_Vanishing_VanishesTo_pullChart
import Theorems.hex_b8.hex_e3.Thm_GlobalTheory_Vanishing_germ_pullChart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.Adelic (cutIdeal)
open H0
variable {k k' : Type} [CommRing k] [CommRing k'] {Y Y' T : Scheme.{0}} {φ : Y' ⟶ Y}
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} {B : LB Y} {B' : LB Y'} {O : Y.Opens}
  {I : Y.IdealSheafData} {I' : Y'.IdealSheafData} {n : ℕ}
  (hI : ∀ z, stalkId I' z = (stalkId I (φ z)).map (φ.stalkMap z).hom)
include hI
namespace GlobalTheory.Vanishing
theorem _root_.solution [Flat φ] [Surjective φ] (hB' : B'.IsLB)
    (a : ChartPull B' B φ) (w : φ ≫ p = p' ≫ spMap σ) (f : H0 p B O) :
    VanishesTo I' n (pullChart a w le_rfl f) ↔ VanishesTo I n f := by
  refine ⟨fun h => vanishesTo_of_exists fun y _ hy => ?_,
    fun h => h.pullChart a w le_rfl fun z => (hI z).ge⟩
  obtain ⟨z, rfl⟩ := φ.surjective y
  obtain ⟨i, hi⟩ := exists_chart hB' z
  have := vanishesTo_iff_forall.1 h z (show z ∈ φ ⁻¹ᵁ O from hy) i hi
  rw [germ_pullChart, hI, ← Ideal.map_pow, ← Ideal.mem_comap, comap_map_stalkMap] at this
  exact ⟨_, _, this⟩
end GlobalTheory.Vanishing
