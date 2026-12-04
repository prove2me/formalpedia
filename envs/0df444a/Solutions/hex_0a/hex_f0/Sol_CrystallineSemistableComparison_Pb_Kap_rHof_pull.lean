-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.rHof_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:49:47.727953+00:00
-- url     : https://prove2.me/submissions/adee5060-93ec-4153-b2d9-4db1a6b80dd8

import Mathlib
import Definitions.hex_bf.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_RHof
import Definitions.hex_54.hex_34.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_BMapIncl
import Definitions.hex_c2.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_GaloisCupProducts_HomPullGoodRHof
import Theorems.hex_a3.hex_51.Thm_CrystallineSemistableComparison_Pb_Kap_lnMap_id
import Theorems.hex_0e.hex_dc.Thm_CrystallineSemistableComparison_Pb_red_nm
import Theorems.hex_bb.hex_ee.Thm_GlobalTheory_CompanionTheory_RedNat_red_nm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {m : ℕ} {L : Lev (per l K) m}
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c))
  {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (s : ℕ)
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (n j : ℕ) (x : N.Hc false n j) :
    nmHM (nmPullA L u hu) l s none n j (rHof d hc N s n j x) =
      rHof d hc M s n j (B.pullHc (okToOC l K) (B.schMap u hu) false n j x) :=
  (red_nm (d n) (d n) s (nmPullA L u hu) _ _ _ _ _ (hc n) (hc n) _ _ (fun _ _ => rfl) (fun _ => (lnMap_id l n _).symm)
    none j x).symm
end CrystallineSemistableComparison.Pb.Kap
