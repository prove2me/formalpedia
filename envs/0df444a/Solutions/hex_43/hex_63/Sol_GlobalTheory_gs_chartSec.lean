-- Prove2me | solution 1 for GlobalTheory.gs_chartSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:08:19.682547+00:00
-- url     : https://prove2.me/submissions/a05088fd-d232-4130-ad54-6cae6dbf023b

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_bb.hex_db.Thm_GlobalTheory_chartSec_f
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y}
namespace GlobalTheory
theorem _root_.solution (a : ChartPull A' A h) (s : A.Sec) (r : Z ⟶ Y') (z : Z) (i : A'.ι) (hz : r z ∈ A'.U i) :
    gs r z _ ((chartSec a s).f i) = gs (r ≫ h) z _ (s.f (a.idx i)) := by
  rw [chartSec_f]
  exact gs_appLE h _ _ (a.le i) r z hz _
end GlobalTheory
