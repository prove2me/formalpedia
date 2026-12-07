-- Prove2me | solution 1 for P2M_GlobalTheory_CompHS_homWeight___59fcca3811df
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:33:40.929748+00:00
-- url     : https://prove2.me/submissions/9b5b5fc7-700d-422f-8671-86198f566ac6

import Mathlib
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8d.hex_5b.Thm_GlobalTheory_CompHS_goodPt_map
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CxPts
open GlobalTheory.AllWt (secZ exOf wtOf lieFacZ modelWt homN)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag kap)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {r : ℕ}
variable {X : FlagCover Y} {Z : Comp Xo c} (M : Modif (str₀ X Z) (U₀ X Z) (dimFlag Dw))
  (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
namespace GlobalTheory.CompHS
theorem _root_.solution (la : AllWt.Weight Dw) {σ : c.F →+* ℂ} (j : X.F.J) (y : CxPts M.str σ)
    (z : CxPts (flagStr X) (goodOf c σ)) (hz : z.1 = flagPt M y) :
    (homWeight M U x la σ).φ (flagIdx M la j) y = (flagWeight X (U (goodOf c σ)) x la).φ j z :=
  (Weight.pull_φ _ _ _ _ _).trans ((Weight.pull_φ _ _ _ _ _).trans (congrArg ((flagWeight X _ x la).φ j)
    (Subtype.ext ((goodPt_map (f := toFlag M) (z := y) (Category.assoc _ _ _)).trans hz.symm))))
end GlobalTheory.CompHS
