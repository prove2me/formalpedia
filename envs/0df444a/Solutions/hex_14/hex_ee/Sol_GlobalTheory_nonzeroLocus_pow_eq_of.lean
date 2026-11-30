-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_pow_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:58:02.431601+00:00
-- url     : https://prove2.me/submissions/af9f0288-ab94-466c-b979-8f765e3b14e4

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_db.hex_4e.Thm_GlobalTheory_nonzeroLocus_eq_of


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
variable {L : LB X} {l m n : ℕ}
namespace GlobalTheory
theorem _root_.solution (s : (lbPow L n).Sec) (W : X.Opens) (hW : ∀ y ∈ W, ∃ J, y ∈ powChart L J)
    (h : ∀ (y : X) J, y ∈ powChart L J → (IsUnit (gs (𝟙 X) y _ (powFn s J)) ↔ y ∈ W)) : nonzeroLocus s = W := nonzeroLocus_eq_of s W hW h
end GlobalTheory
