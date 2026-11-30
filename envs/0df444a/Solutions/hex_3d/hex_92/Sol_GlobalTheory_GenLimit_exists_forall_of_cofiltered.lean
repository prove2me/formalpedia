-- Prove2me | solution 1 for GlobalTheory.GenLimit.exists_forall_of_cofiltered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:34:24.071321+00:00
-- url     : https://prove2.me/submissions/b7725433-1ae8-4e59-9fd4-e3cd1d872334

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
namespace GlobalTheory.GenLimit
theorem _root_.solution {I : Type} [Category.{0} I] [IsCofiltered I] {i : I} {J : Type}
    [Finite J] (P : J → ∀ j : I, (j ⟶ i) → Prop)
    (mono : ∀ k j j' (g : j' ⟶ j) (f : j ⟶ i), P k j f → P k j' (g ≫ f))
    (ex : ∀ k, ∃ j f, P k j f) : ∃ j f, ∀ k, P k j f := by
  classical
  have := Fintype.ofFinite J
  choose j f hf using ex
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (C := Over i)
    (Finset.univ.image fun k => Over.mk (f k))
  refine ⟨S.left, S.hom, fun k => ?_⟩
  obtain ⟨g⟩ := hS (X := Over.mk (f k)) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have := mono k _ _ g.left (f k) (hf k)
  rwa [show g.left ≫ f k = S.hom from Over.w g] at this
end GlobalTheory.GenLimit
