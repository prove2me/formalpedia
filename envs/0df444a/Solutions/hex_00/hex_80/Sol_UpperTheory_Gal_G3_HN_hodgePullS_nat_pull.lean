-- Prove2me | solution 1 for UpperTheory.Gal.G3.HN.hodgePullS_nat_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:04:58.104726+00:00
-- url     : https://prove2.me/submissions/af395e33-e742-44a7-ae7d-fd0aea3d49cf

import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_OmegaPullSCompRight
import Theorems.hex_32.hex_ea.Thm_UpperTheory_Gal_G3_HN_hodgePullS_hodgePull
import Theorems.hex_31.hex_19.Thm_UpperTheory_Gal_G3_HN_hodgePull_hodgePullS
import Theorems.hex_b6.hex_b8.Thm_UpperTheory_Gal_G3_HN_hodgePullS_congr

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
theorem _root_.solution {X X' Y Y' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {g : X' ⟶ X}
    (hg : g ≫ s = s' ≫ spMap φ) {r : Y ⟶ Sp k} {r' : Y' ⟶ Sp k'} {e : Y' ⟶ Y}
    (he : e ≫ r = r' ≫ spMap φ) {f : Y ⟶ X} (hf : f ≫ s = r) {f' : Y' ⟶ X'} (hf' : f' ≫ s' = r')
    (w : e ≫ f = f' ≫ g) (a b : ℕ) (x : hodgeH s a b) :
    hodgePullS he a b (hodgePull hf a b x) = hodgePull hf' a b (hodgePullS hg a b x) := by
  have hu1 : (e ≫ f) ≫ s = r' ≫ spMap φ := by rw [Category.assoc, hf, he]
  have hu2 : (f' ≫ g) ≫ s = r' ≫ spMap φ := by rw [← w]; exact hu1
  rw [hodgePullS_hodgePull hf he hu1, hodgePull_hodgePullS hg hf' hu2]
  exact hodgePullS_congr w hu1 hu2 a b x
end UpperTheory.Gal.G3.HN
