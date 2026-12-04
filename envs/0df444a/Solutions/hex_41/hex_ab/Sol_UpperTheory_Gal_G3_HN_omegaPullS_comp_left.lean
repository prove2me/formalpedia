-- Prove2me | solution 1 for UpperTheory.Gal.G3.HN.omegaPullS_comp_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:46:44.287199+00:00
-- url     : https://prove2.me/submissions/845185b0-ffca-48ef-a4b5-d2e7de0ac2fd

import Definitions.hex_50.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_HodgeBC_map
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_OmegaPullSCompRight
import Theorems.hex_23.hex_67.Thm_UpperTheory_Gal_G3_HN_formPullS_formPull
import Theorems.hex_63.hex_9c.Thm_GlobalTheory_HodgeCoh_omegaPull_toOmega
import Theorems.hex_60.hex_58.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_HBC_omegaPullS_toOmega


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
theorem _root_.solution {X Y Y' : Scheme.{0}} {s : X ⟶ Sp k} {r : Y ⟶ Sp k} {r' : Y' ⟶ Sp k'}
    {f : Y ⟶ X} {e : Y' ⟶ Y} (hf : f ≫ s = r) (he : e ≫ r = r' ≫ spMap φ)
    (hu : (e ≫ f) ≫ s = r' ≫ spMap φ) (j : ℕ) :
    omegaPullS hu j = omegaPull hf j ≫ (Scheme.Modules.pushforward f).map (omegaPullS he j) := by
  apply omega_hom_ext
  intro V y
  rw [omegaPullS_toOmega]
  show _ = (ConcreteCategory.hom ((omegaPullS he j).val.app (op (f ⁻¹ᵁ V))))
    ((ConcreteCategory.hom ((omegaPull hf j).val.app (op V))) ((ConcreteCategory.hom ((toOmega s j).app (op V))) y))
  rw [omegaPull_toOmega, omegaPullS_toOmega, formPullS_formPull hf he hu]
  rfl
end UpperTheory.Gal.G3.HN
