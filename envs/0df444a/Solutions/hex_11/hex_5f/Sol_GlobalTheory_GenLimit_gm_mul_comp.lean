-- Prove2me | solution 1 for GlobalTheory.GenLimit.gm_mul_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:51:05.386406+00:00
-- url     : https://prove2.me/submissions/6eb988ec-d450-4229-9ac7-737f95a89daa

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_99.hex_11.Thm_GlobalTheory_GenLimit_gm_comp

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
namespace GlobalTheory.GenLimit
theorem _root_.solution {X X' Y Z : Scheme.{0}} (r : Z ⟶ Y) (q : Y ⟶ X) (q' : Y ⟶ X') (z : Z)
    {U V : X.Opens} {W : X'.Opens} (hU : q (r z) ∈ U) (hV : q (r z) ∈ V) (hW : q' (r z) ∈ W)
    {a : Γ(X, U)ˣ} {b : Γ(X', W)ˣ} {d : Γ(X, V)ˣ}
    (h : gm q (r z) U a = gm q' (r z) W b * gm q (r z) V d) :
    gm (r ≫ q) z U a = gm (r ≫ q') z W b * gm (r ≫ q) z V d := by
  rw [gm_comp r q z U hU, gm_comp r q z V hV, gm_comp r q' z W hW, h, map_mul]
end GlobalTheory.GenLimit
