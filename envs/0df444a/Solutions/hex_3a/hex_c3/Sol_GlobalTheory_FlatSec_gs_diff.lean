-- Prove2me | solution 1 for GlobalTheory.FlatSec.gs_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:46.637673+00:00
-- url     : https://prove2.me/submissions/fc9b4a6f-d309-4674-866c-4ca53a591bee

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Theorems.hex_50.hex_f5.Thm_GlobalTheory_LBGerm_gs_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.FlatSec
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' Z : Scheme.{0}}
namespace GlobalTheory.FlatSec
theorem _root_.solution {M : LB X} {V W : X.Opens} {k l : M.ι} (hV : V ≤ M.U k) (hW : W ≤ M.U l) (a : Γ(X, V)) (b : Γ(X, W))
    (r : Z ⟶ X) (z : Z) (h : r z ∈ V ⊓ W) :
    gs r z (V ⊓ W) (rs X inf_le_left a - rs X (inf_le_inf hV hW) (M.g k l).val * rs X inf_le_right b) =
      gs r z V a - (gm r z (M.U k ⊓ M.U l) (M.g k l)).val * gs r z W b := by
  rw [LBGerm.gs_sub r z _ h, gs_mul r z _ h, gs_res r z _ h, gs_res r z _ h, gs_res r z _ h,
    gs_unit r z (M.U k ⊓ M.U l) ⟨hV h.1, hW h.2⟩]
end GlobalTheory.FlatSec
