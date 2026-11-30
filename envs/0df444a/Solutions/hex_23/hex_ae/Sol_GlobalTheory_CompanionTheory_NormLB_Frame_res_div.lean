-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLB.Frame.res_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:28:45.456394+00:00
-- url     : https://prove2.me/submissions/0307c5d6-5423-4e4a-a3b9-2ed206d85ea7

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}
namespace GlobalTheory.CompanionTheory.NormLB
namespace Frame
theorem _root_.solution (hL : L.IsLB) (e : Frame L W) (e' : Frame L W') {T T' : X.Opens} (hT : T ≤ W) (hT' : T ≤ W')
    (h : T' ≤ T) : Semi.res h (e.div hL e' T hT hT') = e.div hL e' T' (h.trans hT) (h.trans hT') :=
  unit_ext fun x hx => by
    obtain ⟨i, hi⟩ := exists_chart hL x
    rw [gm_res _ x _ hx, e.gm_div hL e' hT hT' i (h hx) hi, e.gm_div hL e' _ _ i hx hi]
end Frame
end GlobalTheory.CompanionTheory.NormLB
