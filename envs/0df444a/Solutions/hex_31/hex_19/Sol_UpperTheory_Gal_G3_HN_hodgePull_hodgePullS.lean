-- Prove2me | solution 1 for UpperTheory.Gal.G3.HN.hodgePull_hodgePullS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:34:35.04137+00:00
-- url     : https://prove2.me/submissions/ea857802-856b-43ae-bb01-33c7f0855109

import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_OmegaPullSCompRight
import Theorems.hex_2f.hex_c5.Thm_UpperTheory_Gal_G3_HN_omegaPullS_comp_right
import Theorems.hex_94.hex_70.Thm_GlobalTheory_SheafPull_pull_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3 UpperTheory.Gal.G3.HN
open PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC
variable {k k' : Type} [CommRing k] [CommRing k'] {φ : k →+* k'}
namespace UpperTheory.Gal.G3.HN
theorem _root_.solution {X X' Y' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {r' : Y' ⟶ Sp k'}
    {g : X' ⟶ X} {f' : Y' ⟶ X'} (hg : g ≫ s = s' ≫ spMap φ) (hf' : f' ≫ s' = r')
    (hu : (f' ≫ g) ≫ s = r' ≫ spMap φ) (j q : ℕ) (x : hodgeH s j q) :
    hodgePull hf' j q (hodgePullS hg j q x) = hodgePullS hu j q x := by
  unfold hodgePullS hodgePull
  change (cohOn.toH' _ _ _).symm (SheafPull.pull _ (toAbSheafPush (omegaPull hf' j)) _ _
      ((cohOn.toH' _ _ _) ((cohOn.toH' _ _ _).symm (SheafPull.pull _ (toAbSheafPush (omegaPullS hg j)) _ _
        ((cohOn.toH' _ _ _) x))))) =
    (cohOn.toH' _ _ _).symm (SheafPull.pull _ (toAbSheafPush (omegaPullS hu j)) _ _ ((cohOn.toH' _ _ _) x))
  rw [AddEquiv.apply_symm_apply]
  congr 1
  refine (SheafPull.pull_pull g.base f'.base (toAbSheafPush (omegaPullS hg j))
    (toAbSheafPush (omegaPull hf' j)) q _ _ _).trans ?_
  rw [omegaPullS_comp_right hg hf' hu]
  rfl
end UpperTheory.Gal.G3.HN
