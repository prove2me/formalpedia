-- Prove2me | solution 1 for GlobalTheory.GenLimit.exists_unit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:43:53.993005+00:00
-- url     : https://prove2.me/submissions/eba51c90-6ba2-4bbf-9caf-08dd6937c046

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_e1.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_id_pull
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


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
variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
include hc
namespace GlobalTheory.GenLimit
theorem _root_.solution {i : I} (U : (D.obj i).Opens)
    (hU : IsCompact (U : Set (D.obj i))) (s t : Γ(D.obj i, U)ˣ)
    (h : ∀ z, c.π.app i z ∈ U → gm (c.π.app i) z _ s = gm (c.π.app i) z _ t) :
    ∃ (j : I) (f : j ⟶ i), ∀ y, D.map f y ∈ U → gm (D.map f) y _ s = gm (D.map f) y _ t := by
  have h1 : pullU (c.π.app i) U s = pullU (c.π.app i) U t := unit_ext fun z hz => by
    rw [gm_id_pull _ _ _ hz, gm_id_pull _ _ _ hz, h z hz]
  obtain ⟨j, f, hf⟩ := exists_app_map_eq_map_of_isLimit D c hc hU s.val t.val
    (congrArg Units.val h1)
  refine ⟨j, f, fun y hy => ?_⟩
  apply Units.ext
  rw [gm_val _ _ _ hy, gm_val _ _ _ hy]
  exact congrArg _ hf
end GlobalTheory.GenLimit
