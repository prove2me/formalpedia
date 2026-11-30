-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLB.Frame.mem_basicOpen_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:20:23.65411+00:00
-- url     : https://prove2.me/submissions/d29be3c8-9a61-4285-ae69-fe7b02ff42a8

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_7f.hex_76.Thm_GlobalTheory_mem_nonzeroLocus_iff_powFn
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart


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
theorem _root_.solution (hL : L.IsLB) (e : Frame L W) {n : ℕ} (s : (lbPow L n).Sec) {x : X} (hx : x ∈ W) :
    x ∈ X.basicOpen (e.fn hL s) ↔ x ∈ nonzeroLocus s := by
  obtain ⟨i, hi⟩ := exists_chart hL x
  refine (isUnit_gs_iff (𝟙 X) x W hx _).symm.trans ?_
  rw [mem_nonzeroLocus_iff_powFn s (J := fun _ => i) (mem_powChart.2 hi),
    ← e.gs_fn hL s i hx hi, ← Units.val_pow_eq_pow_val, Units.isUnit_mul_units]
end Frame
end GlobalTheory.CompanionTheory.NormLB
