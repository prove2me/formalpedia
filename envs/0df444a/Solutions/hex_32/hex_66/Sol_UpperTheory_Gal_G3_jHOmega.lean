-- Prove2me | solution 1 for UpperTheory.Gal.G3.jHOmega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:58.090657+00:00
-- url     : https://prove2.me/submissions/88ef9713-82fe-416d-aa01-c1448df75019

import Definitions.hex_2f.hex_27.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CechCubeBaseChange_BcSumSingle
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_OmegaPullSCompRight
import Definitions.hex_36.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_Leaves
import Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapSecEq
import Definitions.hex_9a.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_JHOmega
import Theorems.hex_60.hex_58.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_HBC_omegaPullS_toOmega
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC UpperTheory.Gal.G3.HN
namespace UpperTheory.Gal.G3
theorem _root_.solution :
    PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.P_equiv → PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.P_forms → PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.P_sections → PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.P_affine → PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC.P_omega := by
  intro hE hF hS hA k k' _ _ _ J e X X' s s' g h a V hV
  letI := algΓ s
  letI := algΓ s'
  haveI : IsAffineHom g := hA k k' (algebraMap k k') X X' s s' g h
  have hV' : IsAffineOpen (g ⁻¹ᵁ V) := hV.preimage g
  have hForms : IsBC e (formPullS h.w V a) :=
    hF k k' J e _ _ _ (semiHom_appSecS h.w V) (hS k k' J e X X' s s' g h V hV) a
  refine hE k k' J e _ _ _ _ (formPullS h.w V a) (omSecEquiv s a ⟨V, hV⟩).symm
    (omSecEquiv s' a ⟨g ⁻¹ᵁ V, hV'⟩) _ (fun x ↦ ?_) hForms
  obtain ⟨y, rfl⟩ := (omSecEquiv s a ⟨V, hV⟩).surjective x
  rw [LinearEquiv.symm_apply_apply]
  exact omegaPullS_toOmega h.w a V y
end UpperTheory.Gal.G3
