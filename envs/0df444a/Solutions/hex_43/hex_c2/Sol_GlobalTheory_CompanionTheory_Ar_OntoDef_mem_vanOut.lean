-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OntoDef.mem_vanOut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:26:32.512717+00:00
-- url     : https://prove2.me/submissions/f22c5af2-6cee-4ca9-ae57-acce8d4cf8e7

import Mathlib
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Theorems.hex_bc.hex_2d.Thm_GlobalTheory_FlagMod_Frames_isLB_LL
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_c3.hex_15.Thm_GlobalTheory_Vanishing_isUnit_ger_iff
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OntoDef
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.CompHS
open GlobalTheory.AllWt (secZ exOf)
open GlobalTheory.FlagMod (FlagCover)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y)
variable {X} {e : Ix Dw → ℤ}
namespace GlobalTheory.CompanionTheory.Ar.OntoDef
theorem _root_.solution {s : H0 (flagStr X) (X.LL e) ⊤} :
    s ∈ vanOut X e ↔ ∀ y, y ∉ flagOpen X → y ∉ nonzeroLocus (toSec s) := by
  refine forall₂_congr fun y _ => ⟨fun h hy => ?_, fun h i hi hu => h ((isUnit_ger_iff _ hi).1 (by rwa [ger_toSec]))⟩
  obtain ⟨i, hi⟩ := exists_chart (X.F.isLB_LL e) y
  exact h i hi (by rw [← ger_toSec]; exact (isUnit_ger_iff _ hi).2 hy)
end GlobalTheory.CompanionTheory.Ar.OntoDef
