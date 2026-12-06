-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NuPhi.nu_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:11.327344+00:00
-- url     : https://prove2.me/submissions/0d6aee5a-6b05-40df-ad39-e5297b797af3

import Mathlib
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_77.hex_e3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CrSEqOne
import Definitions.hex_da.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TeichmullerNuFrobeniusCompat
import Theorems.hex_e3.hex_c0.Thm_GlobalTheory_CompanionTheory_NuPhi_cr_square_semi
import Theorems.hex_77.hex_36.Thm_GlobalTheory_CompanionTheory_NuPhi_phiP_phi
import Theorems.hex_e8.hex_27.Thm_CrystallineSemistableComparison_PAlg_dpP_phi
import Theorems.hex_c7.hex_1d.Thm_CrystallineSemistableComparison_PAlg_phi_cris
import Theorems.hex_97.hex_f6.Thm_CrystallineSemistableComparison_Pb_Mid_phiP_cris
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NuPhi
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.NuPhi
theorem _root_.solution {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (r : CrystallineSemistableComparison.Res l K) {N : ℕ} (hT : Mid.TeichmullerCongruence r N) (M : Model l K) (n j : ℕ) (x : B.Hc (B.schFn M.p) (okToOC l K) true n j) :
    Mid.nu r M n j hT (B.phiHc (B.schFn M.p) (okToOC l K) n j x) = phiM r M n j (Mid.nu r M n j hT x) := by
  exact cr_square_semi (Mid.phiA l (N + 1))
    (B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := B.bs l true n) (b' := B.bs l true n) (ht := rfl) (ht' := rfl) ((base l).phi n) rfl
      ((base l).dpP_phi n) (B.phiPt (B.schFn M.p) (okToOC l K) n) fun _ y r =>
        ((congrArg y.1.1 (B.phi_mk (base l) n r)).trans (map_pow y.1.1 _ l)).symm)
    (Mid.mOut r M n hT)
    (Mid.mOut r M n hT)
    (B.crMor (F := B.schFn M.p) (F' := B.schFn M.p) (b := B.bs l true n) (b' := B.bs l true n) (ht := rfl) (ht' := rfl)
      ((base l).phi n) rfl ((base l).dpP_phi n) (phiPtT _ n _) fun _ y r =>
        ((congrArg y.1.1 (B.phi_mk (base l) n r)).trans (map_pow y.1.1 _ l)).symm)
    ((base l).phi_cris n) (Mid.phiP_cris n N) (Mid.phiP_cris n N) ((base l).phi_cris n)
    (fun x => (phiP_phi n N x)) (fun _ _ => rfl) j x
end GlobalTheory.CompanionTheory.NuPhi
