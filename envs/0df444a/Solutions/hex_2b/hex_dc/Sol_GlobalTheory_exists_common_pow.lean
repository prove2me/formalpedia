-- Prove2me | solution 1 for GlobalTheory.exists_common_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:31:43.028826+00:00
-- url     : https://prove2.me/submissions/bea9db7f-d481-43b9-b89f-e5aa555ec80b

import Mathlib
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Theorems.hex_c8.hex_af.Thm_GlobalTheory_nonzeroLocus_secCast
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_nonzeroLocus_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {X Y : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory
theorem _root_.solution {ι : Type*} [Finite ι] (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) (s : ∀ i, (lbPow L (n i)).Sec) :
    ∃ N, 1 ≤ N ∧ ∃ t : ι → (lbPow L N).Sec, ∀ i, nonzeroLocus (t i) = nonzeroLocus (s i) := by
  classical
  have := Fintype.ofFinite ι
  have hpos : 0 < ∏ i, n i := Finset.prod_pos fun i _ => hn i
  choose k hk using fun i => Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  refine ⟨∏ i, n i, hpos, fun i => secCast (hk i).symm (secPow (s i) (k i)), fun i => ?_⟩
  rw [nonzeroLocus_secCast, nonzeroLocus_secPow]
  exact Nat.pos_of_mul_pos_left ((hk i) ▸ hpos)
end GlobalTheory
